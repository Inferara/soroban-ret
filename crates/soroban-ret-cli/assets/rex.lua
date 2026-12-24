-- Adds "Explore Soroban Contract" to Rex's command palette.
-- Written by `soroban-ret rex-setup`, which replaces it when run again: put
-- your own changes, such as a key for it, in init.lua.

local program = "@PROGRAM@"

local function ask(prompt)
  local answer, why, detail = rex.ui.pick(prompt)
  if answer == nil and why ~= "cancelled" then
    error("No answer: " .. tostring(detail or why), 0)
  end
  return answer
end

-- The folder that the focused terminal is in, if there is one.
local function folder_of(ctx)
  if not ctx.block_id then return nil end
  local process = rex.block.call("com.superlogical.terminal", "process", {
    block_id = ctx.block_id,
  })
  local running = process and (process.foreground or process.child)
  return running and running.cwd
end

-- Contracts opened lately and those built in the folder, or one typed in.
local function pick_contract(folder)
  local found, err = rex.exec({ program, "contracts", folder }, { timeout = 10 })
  if not found then error(err, 0) end
  if not found.ok then error(found.stderr, 0) end
  local contracts = rex.json.decode(found.stdout)
  local items = {}
  for i, contract in ipairs(contracts) do
    items[i] = {
      id = tostring(i),
      title = contract.title,
      subtitle = contract.subtitle,
    }
  end
  local answer = ask{
    title = "Explore a contract",
    placeholder = "Pick one, or type a contract address or a .wasm file",
    items = items,
    allow_other = true,
  }
  if answer == nil then return nil end
  if type(answer) == "table" then
    return (answer.text:gsub("^%s+", ""):gsub("%s+$", "")), nil
  end
  local contract = contracts[tonumber(answer)]
  return contract.input, contract.network
end

rex.action{
  name = "explore_contract",
  title = "Explore Soroban Contract…",
  description = "Read a Stellar contract's decompiled Rust beside its bytecode",
  category = "Soroban",
  keywords = "stellar wasm decompile rust bytecode soroban-ret",
  args = { contract = "string?", network = "string?" },
  run = function(ctx, args)
    if ctx.server then
      error("soroban-ret is set up on another machine than this session's", 0)
    end
    if not ctx.session_id then
      error("Name the session to open it in: rex do -s SESSION explore_contract", 0)
    end
    local folder = folder_of(ctx)
    local contract, network = args.contract, args.network
    if not contract then
      contract, network = pick_contract(folder)
    end
    if not contract or contract == "" then return end

    local home = os.getenv("HOME")
    if home and contract:sub(1, 2) == "~/" then
      contract = home .. contract:sub(2)
    end
    if not network and #contract == 56 and contract:match("^C[A-Z2-7]+$") then
      network = ask{
        title = "Which network is it on?",
        items = {
          { id = "mainnet", title = "Mainnet" },
          { id = "testnet", title = "Testnet" },
        },
      }
      if not network then return end
    end

    local command = { program, "tui", "--pause" }
    if network then
      command[#command + 1] = "--network"
      command[#command + 1] = network
    end
    command[#command + 1] = "--"
    command[#command + 1] = contract
    local window, err = rex.session.new_window{
      window_label = network and contract:sub(1, 4) .. "…" .. contract:sub(-4)
        or contract:match("[^/\\]+$"),
      layout = rex.layout.block{
        flavor = "com.superlogical.terminal.shell",
        options = { command = command, cwd = folder },
      },
    }
    if not window then error(err, 0) end
  end,
}
