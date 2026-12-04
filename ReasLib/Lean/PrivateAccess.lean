module

public import Lean

@[expose] public section

open Lean in
macro "target_private% " value:str : term => do
  let mut name := Name.anonymous
  for part in value.getString.splitOn "." do
    if let some number := part.toNat? then
      name := .num name number
    else
      name := .str name part
  return mkIdent name
