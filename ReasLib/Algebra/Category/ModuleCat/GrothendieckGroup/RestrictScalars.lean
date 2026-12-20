/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Restriction of scalars on finite-module Grothendieck groups

This leaf owns the additive map induced by restricting finite modules along a finite algebra map.
The map is concrete; only preservation of short-exact relations is proposition-valued debt.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory
open CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.ModuleCat.K0

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
  [Module.Finite A B]

/-
API design: the restriction map repeatedly needs the same canonical A-module structure on a finite
B-module.  This named data owner keeps the three required instance pins in one place; callers see a
finite Grothendieck class rather than a `letI` staircase.  The owner is concrete, while only the
relation-preservation theorem below remains proposition-valued debt.
-/

/-- The finite-module Grothendieck class after restricting scalars from `B` to `A`. -/
@[stacks 00K1 "restricted-scalar finite Grothendieck class"]
noncomputable def finiteClass_restrictScalars (M : Type w) [AddCommGroup M] [Module B M]
    [Module.Finite B M] : finite A :=
  let _ : Module A M := Module.restrictScalars A B M
  let _ : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : Module.Finite A M := Module.Finite.trans (R := A) B M
  finiteClass A M

end CategoryTheory.ModuleCat.K0
