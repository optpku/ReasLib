/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Abelian.GrothendieckGroup
public import ReasLib.CategoryTheory.Pretriangulated.Homological.ShiftVanishing
public import ReasLib.CategoryTheory.Pretriangulated.K0.GrothendieckGroup
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Euler Maps on Triangulated Grothendieck Groups

For a shifted homological functor with finite shift support, this leaf builds
the alternating Euler class of an object and its induced homomorphism on
triangulated `K₀`.  The construction is independent of derived categories;
bounded-derived and weak-Serre applications should import this leaf directly.

## Main declarations

* `Functor.eulerClass` is the objectwise alternating `K₀` class.
* `Functor.eulerClass_eq_sum_of_vanishingIn` is its finite computation rule.
* `Functor.eulerK0Map` is the induced map on `TriangulatedK0`.
-/

open CategoryTheory Limits Pretriangulated ZeroObject
open scoped BigOperators

universe vD vA uD uA

namespace CategoryTheory.Functor

section EulerClass

variable {D : Type uD} [Category.{vD} D] [HasShift D ℤ]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (H : D ⥤ A) [H.ShiftSequence ℤ]

/-- The alternating Euler class of `X`, written as a finitely supported sum of shifted values of
`H`. -/
@[stacks 0FCR]
noncomputable def eulerClass (X : D) : GrothendieckGroup A :=
  ∑ᶠ i : ℤ, i.negOnePow • GrothendieckGroup.of ((H.shift i).obj X)

end EulerClass

section EulerK0Map

variable {D : Type uD} [Category.{vD} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (H : D ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]

end EulerK0Map

end CategoryTheory.Functor
