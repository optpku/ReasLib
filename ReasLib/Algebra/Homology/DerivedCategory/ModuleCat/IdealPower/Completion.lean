/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedAction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Quotient
public import ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived completion from ideal-power quotient towers

This leaf owns the canonical maps from a derived module to the quotient-tensor stages and the
property that a morphism presents the corresponding derived-limit comparison.  Over a Noetherian
ring, a functor equipped with these comparisons is a left adjoint to the inclusion of
derived-complete objects.

@stack 0922
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IdealPower

variable {A : Type u} [CommRing A]

local notation "DMod" => DerivedCategory (ModuleCat A)

/-- The quotient map from the regular degree-zero module to the `n`th positive ideal-power
quotient stage. -/
@[stacks 0922 "regular module to an ideal-power quotient stage"]
abbrev quotientMap (I : Ideal A) (n : ℕ) :
    ModuleCat.single0 (ModuleCat.of A A) ⟶ stage I n :=
  ModuleCat.single0Functor.map
    (ModuleCat.ofHom
      (Submodule.mkQ ((I ^ (n + 1)) • (⊤ : Submodule A A))))

-- Proof strategy: unfold `toStage` and `stepMap`, use naturality of the fixed-right action
-- comparison, and reduce to compatibility of successive quotient maps.

-- Proof strategy: unfold `IsCompletionComparison`; the statement is its public specification.

-- Proof strategy: unfold `IsCompletionComparison.isDerivedLimit` and apply the second
-- projection of the witness selected from `hc`.

-- Proof strategy: use the Noetherian powered-Koszul pro-isomorphism to identify `hc` with
-- the canonical derived-completion unit, then apply the reflector fixed-point criterion.

-- Proof strategy: show that `η.app K` is initial among maps from `K` to a derived-complete
-- object using `isDerivedComplete_iff_isIso`, and assemble the resulting universal arrows
-- into the standard left-adjoint criterion.

end CategoryTheory.DerivedCategory.IdealPower
