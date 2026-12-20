/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Lean

/-!
# Referring to private Lean declarations by name

The term macro `target_private%` turns a string containing a fully qualified
internal Lean name into an identifier. It splits the string at dots and
builds a `Lean.Name`, using numeric components for parts that parse as
natural numbers.
-/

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
