/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Colimit.Finiteness
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# A module as a filtered colimit of finitely generated submodules

The finitely generated submodules of a module form a directed system under inclusion.
Every element lies in the cyclic submodule it generates, and the sum of two finitely
generated submodules is finitely generated. The isomorphism
`ModuleCat.fgSystemColimitIso` identifies the direct limit of this system with the
original module in the category of modules.
-/

@[expose] public section

universe u v

namespace ModuleCat

/-- The finitely generated submodule system of a module has the module itself as its colimit. -/
noncomputable def fgSystemColimitIso (R : Type u) (M : Type (max u v)) [Ring R] [AddCommGroup M]
    [Module R M] [DecidableEq (Submodule R M)] :
    ModuleCat.of R (Module.DirectLimit (fun N : {N : Submodule R M // N.FG} => N.1)
      (Module.fgSystem R M)) ≅ ModuleCat.of R M :=
  (Module.fgSystem.equiv R M).toModuleIso

end ModuleCat
