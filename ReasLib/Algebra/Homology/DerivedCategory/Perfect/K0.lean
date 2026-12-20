/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Basic
public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective.K0
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Subcategory
public import ReasLib.CategoryTheory.Pretriangulated.K0.GrothendieckGroup
import Mathlib.Tactic.CrossRefAttribute

/-!
# K₀ of perfect derived modules

This leaf owns the source-facing Euler-characteristic map and the additive K₀ comparison
interface for perfect derived `R`-modules.  Existence and independence arguments remain Prop
statements, so no proof-dependent choice is exported as a canonical datum.

@stack 0AFY
@stack 0FCU
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Pretriangulated

noncomputable section

universe u

namespace CategoryTheory

variable (R : Type u) [Ring R]

/-- The source-facing predicate that a class is represented by a bounded finite-projective
complex. -/
@[stacks 0AFY "Euler characteristic represented by a finite-projective complex"]
def IsEulerCharacteristicValue (K : PerfectDerived R)
    (c : ModuleCat.K0.projective R) : Prop :=
  ∃ (L : CochainComplex (ModuleCat R) ℤ) (_ : K.obj ≅ DerivedCategory.Q.obj L)
    (_ : CochainComplex.IsBoundedFiniteProjective L),
    c = L.eulerCharacteristic

-- Proof strategy: assign to each perfect object the Euler class of a bounded finite-projective
-- representative; prove independence with `CochainComplex.eulerCharacteristic_eq_of_quasiIso`,
-- then obtain the shift and triangle laws from the shifted representative and mapping-cone
-- formulas and discharge `representative` by the same independence theorem.

-- Proof strategy: descend an Euler-characteristic map through `TriangulatedK0.lift`; construct the
-- inverse from degree-zero finite-projective modules through the projective Grothendieck-group
-- universal property, and verify both inverse laws on the respective object generators using the
-- representative and triangle relations.

-- Proof strategy: derive injectivity from `h.left_inverse.injective` and surjectivity from
-- `h.right_inverse.surjective`.

end CategoryTheory

end
