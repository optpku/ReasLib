/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Scalar multiplication by global units

For a sheaf of modules on a scheme, a unit in the ring of global functions restricts to a
unit on every open subset. The isomorphism `unitScalarIsoApp` is multiplication by that
restricted unit on the module of sections. Its inverse is multiplication by the restricted
inverse unit.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}}

/-- Multiplication by the restriction of a global unit is an isomorphism on sections
of a scheme module over each open subset. -/
noncomputable def unitScalarIsoApp (M : S.Modules) (a : Γ(S, ⊤)ˣ) (U : S.Opens) :
    M.val.obj (.op U) ≅ M.val.obj (.op U) :=
  (LinearEquiv.smulOfUnit (R := Γ(S, U)) (M := M.val.obj (.op U))
    (Units.map (S.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom a)).toModuleIso

end AlgebraicGeometry.Scheme.Modules
