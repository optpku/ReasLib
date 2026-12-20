/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Basic
public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Tactic.CrossRefAttribute

/-!
# Euler classes of finite-projective complexes

The alternating `K₀` class of a bounded finite-projective cochain complex is a concrete complex
level datum.  Representative-independence and additivity are exposed as separate Prop lemmas for
the derived-category owners.

@stack 0AFY
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators

noncomputable section

universe u

namespace CochainComplex

variable {R : Type u} [Ring R]

local notation "Cpx" => CochainComplex (ModuleCat R) ℤ

/-- The alternating-sum Euler class of a bounded finite-projective complex in `K₀(R)`. -/
@[stacks 0AFY "Euler class of a bounded finite-projective complex"]
noncomputable def eulerCharacteristic
    (L : Cpx) [hL : IsBoundedFiniteProjective L] : ModuleCat.K0.projective R :=
  ∑ᶠ i : ℤ,
    i.negOnePow •
      ModuleCat.K0.projectiveOf R
        ⟨L.X i, ⟨hL.finite i, hL.projective i⟩⟩

-- Proof strategy: unfold `eulerCharacteristic`; use `hge` and `hle` to show its summand vanishes
-- outside `Finset.Icc a b`, then apply the finite-support computation rule for `finsum`.

-- Proof strategy: choose a common finite support interval, expand both Euler classes with
-- `eulerCharacteristic_eq_sum_Icc`, reindex by the shift translation on `ℤ`, and simplify the
-- signs using multiplicativity of `Int.negOnePow`.

-- Proof strategy: expand over a bounded interval and telescope the alternating sum using the
-- short exact rows of boundaries, cycles, and terms supplied by acyclicity; each row contributes
-- the defining projective `K₀` relation.

-- Proof strategy: choose finite support bounds for `L` and `M`, expand all three Euler classes,
-- identify each cone term with the product of `M.X i` and the shifted `L.X`, use the projective
-- `K₀` product relation, and reindex the shifted summands.

-- Proof strategy: the mapping cone of a quasi-isomorphism is acyclic; combine
-- `eulerCharacteristic_add_of_mappingCone` with
-- `eulerCharacteristic_eq_zero_of_acyclic` and cancel the zero cone term.

end CochainComplex

end
