-- Let linked Lean identifiers wrap at their natural component boundaries.
function Link(link)
  local label = pandoc.utils.stringify(link.content)
  if link.target:match("%.lean#L%d+$") and label:match("^[%a_][%w_.]*$") then
    local tex = label:gsub("_", "\\_\\allowbreak{}"):gsub("%.", ".\\allowbreak{}")
    link.content = {pandoc.RawInline("latex", "\\texttt{" .. tex .. "}")}
  end
  return link
end
