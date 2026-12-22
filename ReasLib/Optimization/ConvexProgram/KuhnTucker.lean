/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.ConvexProgram.Lagrangian

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Kuhn–Tucker vectors for ordinary convex programs

A Kuhn–Tucker vector has nonnegative inequality multipliers and makes the infimum of
the weighted objective over the ambient constraint set equal the finite primal optimal
value. For coordinate programs with a nonempty ambient set, this condition is
equivalent to a fixed-multiplier infimum above negative infinity that agrees with
both the Lagrangian maximin and minimax values.

At a Kuhn–Tucker vector, primal solutions are exactly the ambient minimizers of the
indicator-extended weighted objective that satisfy feasibility and complementary
slackness. The module also bounds the objective error and the gap between the
original and weighted objectives along a near-optimal feasible sequence.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 28.
-/

public section

open scoped BigOperators

namespace OrdinaryConvexProgram

variable {X ι κ : Type*} [AddCommGroup X] [Module ℝ X]

/-- A point is optimal if it is feasible and minimizes the objective over the feasible set. -/
@[expose] def IsOptimalSolution (P : OrdinaryConvexProgram X ι κ) (x : X) : Prop :=
  x ∈ P.feasibleSet ∧ ∀ y ∈ P.feasibleSet, P.f0 x ≤ P.f0 y

/-- A multiplier pair is a Kuhn–Tucker vector if its inequality coefficients are nonnegative
and the infimum of the weighted objective over the ambient set and the primal optimal value
are the same finite real number. -/
@[expose] noncomputable def IsKuhnTuckerVector [Fintype ι] [Fintype κ]
    (P : OrdinaryConvexProgram X ι κ) (u : (ι → ℝ) × (κ → ℝ)) : Prop :=
  (∀ i, 0 ≤ u.1 i) ∧ ∃ v : ℝ,
    sInf ((fun x => (P.weightedObjective u x : EReal)) '' P.C) = (v : EReal) ∧
    P.optimalValue = (v : EReal)

/-- If the optimal value is a finite real `v`, there is a feasible sequence whose
objective values at index `k` are bounded above by `v + 1 / (k + 1)`. -/
theorem exists_nearOptimalSequence
    (P : OrdinaryConvexProgram X ι κ) {v : ℝ}
    (hopt : P.optimalValue = (v : EReal)) :
    ∃ xSeq : ℕ → X,
      (∀ k : ℕ, xSeq k ∈ P.feasibleSet) ∧
      ∀ k : ℕ, P.f0 (xSeq k) ≤ v + 1 / ((k : ℝ) + 1) := by
  have hImageNonempty :
      (((fun x => ((P.f0 x : ℝ) : EReal)) '' P.feasibleSet) : Set EReal).Nonempty := by
    -- If the feasible image were empty, the optimal value would be `⊤`, not a finite real.
    by_contra hEmpty
    have hImageEmpty :
        ((fun x => ((P.f0 x : ℝ) : EReal)) '' P.feasibleSet) = ∅ := by
      simpa [Set.not_nonempty_iff_eq_empty] using hEmpty
    rw [OrdinaryConvexProgram.optimalValue, hImageEmpty, sInf_empty] at hopt
    exact (EReal.coe_ne_top v) hopt.symm
  have hApprox :
      ∀ k : ℕ, ∃ x : X,
        x ∈ P.feasibleSet ∧ P.f0 x ≤ v + 1 / ((k : ℝ) + 1) := by
    intro k
    have hklt :
        P.optimalValue < ((v + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
      rw [hopt]
      exact EReal.coe_lt_coe_iff.2 <| by
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    rw [OrdinaryConvexProgram.optimalValue] at hklt
    obtain ⟨μ, hμmem, hμlt⟩ := exists_lt_of_csInf_lt hImageNonempty hklt
    rcases hμmem with ⟨x, hxFeas, rfl⟩
    refine ⟨x, hxFeas, ?_⟩
    exact le_of_lt (EReal.coe_lt_coe_iff.1 hμlt)
  classical
  choose xSeq hxSeqFeas hxSeqNear using hApprox
  -- Package the pointwise choices into the desired near-optimal feasible sequence.
  exact ⟨xSeq, hxSeqFeas, hxSeqNear⟩

end OrdinaryConvexProgram

namespace BookOrdinaryConvexProgram

variable {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)

private theorem lagrangianPrimalInf_lt_top (hC : P.constraintSet.Nonempty) (u : Fin m → ℝ) :
    P.lagrangianPrimalInf u < (⊤ : EReal) := by
  classical
  obtain ⟨x, hx⟩ := hC
  have hxC : x ∈ P.asOrdinaryConvexProgram.C := hx
  refine (P.lagrangianPrimalInf_le_lagrangian u x).trans_lt ?_
  simp only [lagrangianAtCoordinates, OrdinaryConvexProgram.lagrangian, ite_eq_left hxC]
  split
  · exact EReal.coe_lt_top _
  · exact bot_lt_top

/-- At a Kuhn–Tucker vector the fixed-multiplier Lagrangian infimum equals the primal
optimal value. -/
theorem lagrangianPrimalInf_eq_optimalValue_of_isKuhnTucker {uStar : Fin m → ℝ}
    (hKT : P.asOrdinaryConvexProgram.IsKuhnTuckerVector (P.splitMultipliers uStar)) :
    P.lagrangianPrimalInf uStar = P.asOrdinaryConvexProgram.optimalValue := by
  obtain ⟨hu, v, hInf, hOpt⟩ := hKT
  exact (P.kuhnTuckerInf_eq_lagrangianPrimalInf hu).symm.trans (hInf.trans hOpt.symm)

/-- On an empty ambient constraint set the fixed-multiplier primal infimum is strictly above
bottom and equals the maximin and minimax, yet the multiplier has no finite Kuhn–Tucker value. -/
theorem not_minimax_imp_kuhnTucker_of_empty (uStar : Fin m → ℝ)
    (hconstraint : P.constraintSet = (∅ : Set (Fin n → ℝ))) :
    ¬ (((⊥ : EReal) < P.lagrangianPrimalInf uStar ∧
          P.lagrangianPrimalInf uStar = P.lagrangianMaximin ∧
          P.lagrangianMaximin = P.lagrangianMinimax) →
        P.asOrdinaryConvexProgram.IsKuhnTuckerVector (P.splitMultipliers uStar)) := by
  intro hreverse
  obtain ⟨hu, v, hInf, _⟩ :=
    hreverse (P.minimax_chain_of_constraintSet_eq_empty uStar hconstraint)
  have htop : (⊤ : EReal) = (v : EReal) := calc
    (⊤ : EReal) = P.lagrangianPrimalInf uStar :=
      (P.lagrangianPrimalInf_eq_top_of_constraintSet_eq_empty uStar hconstraint).symm
    _ = _ := (P.kuhnTuckerInf_eq_lagrangianPrimalInf hu).symm.trans hInf
  exact (ne_of_lt (EReal.coe_lt_top v)) htop.symm

/-- When the ambient constraint set is empty, the strict lower bound and equality of
the three Lagrangian extrema cannot characterize Kuhn–Tucker vectors. -/
theorem not_kuhnTucker_minimax_iff_of_empty (uStar : Fin m → ℝ)
    (hconstraint : P.constraintSet = (∅ : Set (Fin n → ℝ))) :
    ¬ (P.asOrdinaryConvexProgram.IsKuhnTuckerVector (P.splitMultipliers uStar) ↔
        (⊥ : EReal) < P.lagrangianPrimalInf uStar ∧
          P.lagrangianPrimalInf uStar = P.lagrangianMaximin ∧
          P.lagrangianMaximin = P.lagrangianMinimax) :=
  fun h => P.not_minimax_imp_kuhnTucker_of_empty uStar hconstraint h.mpr

/-- The Lagrangian at a Kuhn–Tucker vector and a primal optimal solution equals
the primal optimal value. -/
theorem lagrangian_eq_optimalValue_of_kuhnTucker {uStar : Fin m → ℝ} {xBar : Fin n → ℝ}
    (hKT : P.asOrdinaryConvexProgram.IsKuhnTuckerVector (P.splitMultipliers uStar))
    (hxOpt : P.asOrdinaryConvexProgram.IsOptimalSolution xBar) :
    P.lagrangianAtCoordinates uStar xBar = P.asOrdinaryConvexProgram.optimalValue := by
  have hobj : (P.objective xBar : EReal) ≤ P.asOrdinaryConvexProgram.optimalValue := by
    apply le_sInf
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hxOpt.2 x hx)
  apply le_antisymm
  · exact (P.asOrdinaryConvexProgram.lagrangian_le_objective_of_feasible
      (P.splitMultipliers uStar) hxOpt.1).trans hobj
  · rw [← P.lagrangianPrimalInf_eq_optimalValue_of_isKuhnTucker hKT]
    exact P.lagrangianPrimalInf_le_lagrangian uStar xBar

/-- A Kuhn–Tucker vector makes its fixed-multiplier primal infimum, the maximin and
the minimax equal to the primal optimal value. -/
theorem extremalValues_eq_optimalValue_of_kuhnTucker {uStar : Fin m → ℝ}
    (hKT : P.asOrdinaryConvexProgram.IsKuhnTuckerVector (P.splitMultipliers uStar)) :
    P.lagrangianPrimalInf uStar = P.asOrdinaryConvexProgram.optimalValue ∧
      P.lagrangianMaximin = P.asOrdinaryConvexProgram.optimalValue ∧
      P.lagrangianMinimax = P.asOrdinaryConvexProgram.optimalValue := by
  have hprimal := P.lagrangianPrimalInf_eq_optimalValue_of_isKuhnTucker hKT
  have hminimax := P.lagrangianMinimax_eq_optimalValue
  refine ⟨hprimal, le_antisymm ?_ ?_, hminimax⟩
  · exact P.lagrangianMaximin_le_lagrangianMinimax.trans_eq hminimax
  · rw [← hprimal]
    exact le_sSup ⟨uStar, rfl⟩

/-- At a Kuhn–Tucker vector the fixed-multiplier primal infimum lies strictly above bottom
and coincides with the maximin and minimax. -/
theorem minimax_chain_of_kuhnTucker {uStar : Fin m → ℝ}
    (hKT : P.asOrdinaryConvexProgram.IsKuhnTuckerVector (P.splitMultipliers uStar)) :
    (⊥ : EReal) < P.lagrangianPrimalInf uStar ∧
      P.lagrangianPrimalInf uStar = P.lagrangianMaximin ∧
      P.lagrangianMaximin = P.lagrangianMinimax := by
  obtain ⟨hprimal, hmaximin, hminimax⟩ := P.extremalValues_eq_optimalValue_of_kuhnTucker hKT
  obtain ⟨_, v, _, hopt⟩ := hKT
  exact ⟨by rw [hprimal, hopt]; exact EReal.bot_lt_coe v,
    hprimal.trans hmaximin.symm, hmaximin.trans hminimax.symm⟩

/-- On a nonempty ambient constraint set a multiplier is a Kuhn–Tucker vector if its
primal infimum lies strictly above bottom and equals the maximin and minimax. -/
theorem kuhnTucker_of_minimax_chain (hconstraint_nonempty : P.constraintSet.Nonempty)
    (uStar : Fin m → ℝ) :
    ((⊥ : EReal) < P.lagrangianPrimalInf uStar ∧
        P.lagrangianPrimalInf uStar = P.lagrangianMaximin ∧
        P.lagrangianMaximin = P.lagrangianMinimax) →
      P.asOrdinaryConvexProgram.IsKuhnTuckerVector (P.splitMultipliers uStar) := by
  rintro ⟨hbot, hmaximin, hminimax⟩
  have hu := P.multiplier_nonneg_of_bot_lt_lagrangianPrimalInf hconstraint_nonempty hbot
  have htop := P.lagrangianPrimalInf_lt_top hconstraint_nonempty uStar
  have hfinite := EReal.coe_toReal (ne_of_lt htop) (ne_of_gt hbot)
  have hopt := hmaximin.trans (hminimax.trans P.lagrangianMinimax_eq_optimalValue)
  exact ⟨hu, (P.lagrangianPrimalInf uStar).toReal,
    (P.kuhnTuckerInf_eq_lagrangianPrimalInf hu).trans hfinite.symm,
    hopt.symm.trans hfinite.symm⟩

/-- On a nonempty ambient constraint set, simultaneous attainment of the fixed-multiplier
infimum and the minimax at a common maximin value yields a Kuhn–Tucker vector and a primal
optimal solution. -/
theorem kuhnTucker_and_optimalSolution_of_attained_minimax
    (hconstraint_nonempty : P.constraintSet.Nonempty) (uStar : Fin m → ℝ) (xBar : Fin n → ℝ)
    (hprimal_attain : P.lagrangianAtCoordinates uStar xBar = P.lagrangianPrimalInf uStar)
    (hminimax_attain :
      sSup (Set.range fun u : Fin m → ℝ => P.lagrangianAtCoordinates u xBar) =
        P.lagrangianMinimax)
    (hchain :
      P.lagrangianPrimalInf uStar = P.lagrangianMaximin ∧
        P.lagrangianMaximin = P.lagrangianMinimax) :
    P.asOrdinaryConvexProgram.IsKuhnTuckerVector (P.splitMultipliers uStar) ∧
      P.asOrdinaryConvexProgram.IsOptimalSolution xBar := by
  have hcommon := hchain.1.trans hchain.2
  have hcolumn := hminimax_attain.trans hcommon.symm
  have hcolumn_lt_top :
      sSup (Set.range fun u : Fin m → ℝ => P.lagrangianAtCoordinates u xBar) < (⊤ : EReal) :=
    hcolumn.trans_lt (P.lagrangianPrimalInf_lt_top hconstraint_nonempty uStar)
  have hx : xBar ∈ P.asOrdinaryConvexProgram.feasibleSet := by
    by_contra hx
    exact (ne_of_lt hcolumn_lt_top) (P.lagrangianDualSup_eq_top_of_not_feasible hx)
  have hobj := (P.lagrangianDualSup_eq_objective_of_feasible hx).symm.trans hminimax_attain
  have hopt := hobj.trans P.lagrangianMinimax_eq_optimalValue
  have hcenter : P.lagrangianAtCoordinates uStar xBar = (P.objective xBar : EReal) :=
    hprimal_attain.trans (hcommon.trans hobj.symm)
  have hbot : (⊥ : EReal) < P.lagrangianPrimalInf uStar := by
    rw [← hprimal_attain, hcenter]
    exact EReal.bot_lt_coe _
  refine ⟨P.kuhnTucker_of_minimax_chain hconstraint_nonempty uStar ⟨hbot, hchain⟩, hx, ?_⟩
  intro y hy
  apply EReal.coe_le_coe_iff.mp
  change (P.objective xBar : EReal) ≤ (P.objective y : EReal)
  rw [hopt]
  exact sInf_le ⟨y, hy, rfl⟩

/-- On a nonempty ambient constraint set, a multiplier is a Kuhn–Tucker vector exactly
when its primal infimum is above bottom and equals the maximin and minimax. In that case
the three extrema equal the primal optimal value, which is also the Lagrangian value at
any primal optimal solution. -/
theorem kuhnTucker_minimax_characterization
    (hconstraint_nonempty : P.constraintSet.Nonempty)
    (uStar : Fin m → ℝ) (xBar : Fin n → ℝ) :
    (((P.asOrdinaryConvexProgram.IsKuhnTuckerVector (P.splitMultipliers uStar) ∧
          P.asOrdinaryConvexProgram.IsOptimalSolution xBar) →
        P.lagrangianAtCoordinates uStar xBar = P.asOrdinaryConvexProgram.optimalValue) ∧
      (P.asOrdinaryConvexProgram.IsKuhnTuckerVector (P.splitMultipliers uStar) ↔
        (⊥ : EReal) < P.lagrangianPrimalInf uStar ∧
          P.lagrangianPrimalInf uStar = P.lagrangianMaximin ∧
          P.lagrangianMaximin = P.lagrangianMinimax) ∧
      (P.asOrdinaryConvexProgram.IsKuhnTuckerVector (P.splitMultipliers uStar) →
        P.lagrangianPrimalInf uStar = P.asOrdinaryConvexProgram.optimalValue ∧
          P.lagrangianMaximin = P.asOrdinaryConvexProgram.optimalValue ∧
          P.lagrangianMinimax = P.asOrdinaryConvexProgram.optimalValue)) :=
  ⟨fun h => P.lagrangian_eq_optimalValue_of_kuhnTucker h.1 h.2,
    ⟨P.minimax_chain_of_kuhnTucker, P.kuhnTucker_of_minimax_chain hconstraint_nonempty uStar⟩,
    P.extremalValues_eq_optimalValue_of_kuhnTucker⟩

/-- A coordinate multiplier is a Kuhn–Tucker vector when its inequality weights
are nonnegative and the weighted infimum over the ambient set and the primal optimal value
coincide at a finite real number. This is the ordinary-program predicate with the split
multiplier. -/
@[expose] noncomputable def IsKuhnTuckerVector {n m r : ℕ}
    (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ) : Prop :=
  (∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i) ∧
  ∃ v : ℝ,
    sInf ((fun x => (P.kuhnTuckerObjective lambda x : EReal)) '' P.constraintSet) =
      (v : EReal) ∧
    P.optimalValue = (v : EReal)

/-- A point is an optimal solution of `P` if it is feasible and minimizes the objective over the
feasible set. -/
@[expose] def IsOptimalSolution {n m r : ℕ}
    (P : BookOrdinaryConvexProgram n m r) (x : Fin n → ℝ) : Prop :=
  x ∈ P.feasibleSet ∧ ∀ y ∈ P.feasibleSet, P.objective x ≤ P.objective y

/-- For a zero sum of nonnegative weights times nonpositive values, every value
whose weight is nonzero must vanish. -/
private theorem eq_zero_of_nonzero_weight
    {r : ℕ} {a b : Fin r → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (hb_nonpos : ∀ i, b i ≤ 0)
    (hsum : ∑ i : Fin r, a i * b i = 0) :
    ∀ i : Fin r, a i ≠ 0 → b i = 0 := by
  intro i hai
  have hnonpos : ∀ j : Fin r, j ∈ Finset.univ → a j * b j ≤ 0 :=
    fun j _ => mul_nonpos_of_nonneg_of_nonpos (ha_nonneg j) (hb_nonpos j)
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).1 hsum i (Finset.mem_univ i)
  exact (mul_eq_zero.mp hzero).resolve_left hai

/-- For a Kuhn–Tucker vector, the weighted objective agrees with the original
objective at every primal optimal solution. -/
theorem kuhnTuckerObjective_eq_of_isOptimalSolution
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    {x : Fin n → ℝ} (hx : P.IsOptimalSolution x) (hKT : P.IsKuhnTuckerVector lambda) :
    P.kuhnTuckerObjective lambda x = P.objective x := by
  rcases hKT with ⟨hlambda_nonneg, v, hv, hopt⟩
  rcases hx with ⟨hxFeas, hxOptimal⟩
  have hkuhn_le_obj :
      P.kuhnTuckerObjective lambda x ≤ P.objective x :=
    kuhnTuckerObjective_le_of_feasible P lambda hxFeas
      hlambda_nonneg
  -- Optimality identifies the feasible infimum with the objective value at `x`.
  have hoptimalValue_eq_obj :
      P.optimalValue = ((P.objective x : ℝ) : EReal) := by
    apply le_antisymm
    · rw [BookOrdinaryConvexProgram.optimalValue]
      exact sInf_le ⟨x, hxFeas, rfl⟩
    · rw [BookOrdinaryConvexProgram.optimalValue]
      refine le_sInf ?_
      rintro _ ⟨y, hyFeas, rfl⟩
      exact EReal.coe_le_coe_iff.2 (hxOptimal y hyFeas)
  -- The Kuhn--Tucker infimum is bounded below by its value at `x`.
  have hv_le :
      (v : EReal) ≤ ((P.kuhnTuckerObjective lambda x : ℝ) : EReal) := by
    rw [← hv]
    exact sInf_le ⟨x, hxFeas.1, rfl⟩
  -- Feasibility gives the opposite inequality through the common optimal value.
  have hkuhn_le_v :
      ((P.kuhnTuckerObjective lambda x : ℝ) : EReal) ≤ (v : EReal) := by
    calc
      ((P.kuhnTuckerObjective lambda x : ℝ) : EReal) ≤ ((P.objective x : ℝ) : EReal) := by
        exact EReal.coe_le_coe_iff.2 hkuhn_le_obj
      _ = P.optimalValue := hoptimalValue_eq_obj.symm
      _ = (v : EReal) := hopt
  have hkuhn_eq_v :
      ((P.kuhnTuckerObjective lambda x : ℝ) : EReal) = (v : EReal) :=
    le_antisymm hkuhn_le_v hv_le
  have hobj_eq_v :
      ((P.objective x : ℝ) : EReal) = (v : EReal) := by
    calc
      ((P.objective x : ℝ) : EReal) = P.optimalValue := hoptimalValue_eq_obj.symm
      _ = (v : EReal) := hopt
  -- Equal finite values in `EReal` come from equal real numbers.
  exact EReal.coe_eq_coe_iff.1 <| by
    calc
      ((P.kuhnTuckerObjective lambda x : ℝ) : EReal) = (v : EReal) := hkuhn_eq_v
      _ = ((P.objective x : ℝ) : EReal) := hobj_eq_v.symm

/-- At a Kuhn–Tucker vector, the primal optimal solutions are exactly the ambient
points minimizing the extended weighted objective on the whole space that satisfy all equality
constraints, the weak inequalities at zero multipliers, and the equalities at nonzero
inequality multipliers. -/
theorem kuhnTuckerMinimizerSet_eq_optimalSolutionSet
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    (hKT : P.IsKuhnTuckerVector lambda) :
    {x |
        x ∈ P.constraintSet ∧
        (∀ y : Fin n → ℝ,
          P.extendedKuhnTuckerObjective lambda x ≤ P.extendedKuhnTuckerObjective lambda y) ∧
        (∀ i : Fin r,
          P.inequalityMultipliers lambda i = 0 → P.inequalityConstraint i x ≤ 0) ∧
        (∀ i : Fin r,
          P.inequalityMultipliers lambda i ≠ 0 → P.inequalityConstraint i x = 0) ∧
        (∀ i : Fin (m - r), P.equalityConstraint i x = 0)} =
      {x | P.IsOptimalSolution x} := by
  rcases hKT with ⟨hlambda_nonneg, v, hv, hopt⟩
  have hKT' : P.IsKuhnTuckerVector lambda := ⟨hlambda_nonneg, v, hv, hopt⟩
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hxC, hxMin, hzeroCase, hnonzeroCase, heqCase⟩
    -- The split conditions on zero and nonzero multipliers reconstruct feasibility.
    have hxFeas : x ∈ P.feasibleSet := by
      refine ⟨hxC, ?_, heqCase⟩
      intro i
      by_cases hzero : P.inequalityMultipliers lambda i = 0
      · exact hzeroCase i hzero
      · rw [hnonzeroCase i hzero]
    -- Under these split conditions, every added constraint term vanishes at `x`.
    have hkuhn_eq_obj : P.kuhnTuckerObjective lambda x = P.objective x := by
      have hineq_sum_zero :
          ∑ i : Fin r, P.inequalityMultipliers lambda i * P.inequalityConstraint i x = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        by_cases hzero : P.inequalityMultipliers lambda i = 0
        · simp [hzero]
        · simp [hnonzeroCase i hzero]
      have heq_sum_zero :
          ∑ i : Fin (m - r), P.equalityMultipliers lambda i * P.equalityConstraint i x = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        simp [heqCase i]
      -- With all constraint contributions equal to zero, `h(x) = f₀(x)`.
      unfold BookOrdinaryConvexProgram.kuhnTuckerObjective
      simp [hineq_sum_zero, heq_sum_zero]
    refine ⟨hxFeas, ?_⟩
    intro y hyFeas
    have hyC : y ∈ P.constraintSet := hyFeas.1
    have hxyE := hxMin y
    rw [extendedKuhnTuckerObjective_of_mem P lambda hxC,
      extendedKuhnTuckerObjective_of_mem P lambda hyC] at hxyE
    have hxy :
        P.kuhnTuckerObjective lambda x ≤ P.kuhnTuckerObjective lambda y :=
      EReal.coe_le_coe_iff.1 hxyE
    have hy_le_obj :
        P.kuhnTuckerObjective lambda y ≤ P.objective y :=
      kuhnTuckerObjective_le_of_feasible P lambda hyFeas
        hlambda_nonneg
    -- Minimizing `h + δ_C` on `C` therefore minimizes `f₀` on the feasible set.
    calc
      P.objective x = P.kuhnTuckerObjective lambda x := hkuhn_eq_obj.symm
      _ ≤ P.kuhnTuckerObjective lambda y := hxy
      _ ≤ P.objective y := hy_le_obj
  · intro hxOptimal
    rcases hxOptimal with ⟨hxFeas, hxOptimal⟩
    have hxC : x ∈ P.constraintSet := hxFeas.1
    have hkuhn_eq_obj :
        P.kuhnTuckerObjective lambda x = P.objective x :=
      kuhnTuckerObjective_eq_of_isOptimalSolution P lambda
        ⟨hxFeas, hxOptimal⟩ hKT'
    -- Optimality likewise identifies the program infimum with `f₀(x)`.
    have hoptimalValue_eq_obj :
        P.optimalValue = ((P.objective x : ℝ) : EReal) := by
      apply le_antisymm
      · rw [BookOrdinaryConvexProgram.optimalValue]
        exact sInf_le ⟨x, hxFeas, rfl⟩
      · rw [BookOrdinaryConvexProgram.optimalValue]
        refine le_sInf ?_
        rintro _ ⟨y, hyFeas, rfl⟩
        exact EReal.coe_le_coe_iff.2 (hxOptimal y hyFeas)
    have hkuhn_eq_v :
        ((P.kuhnTuckerObjective lambda x : ℝ) : EReal) = (v : EReal) := by
      calc
        ((P.kuhnTuckerObjective lambda x : ℝ) : EReal) = ((P.objective x : ℝ) : EReal) := by
          simp [hkuhn_eq_obj]
        _ = P.optimalValue := hoptimalValue_eq_obj.symm
        _ = (v : EReal) := hopt
    have heq_sum_zero :
        ∑ i : Fin (m - r), P.equalityMultipliers lambda i * P.equalityConstraint i x = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      exact mul_eq_zero.mpr (Or.inr (hxFeas.2.2 i))
    -- Subtracting the equality-constraint contribution shows the weighted inequality sum is zero.
    have hweighted_eq_zero :
        ∑ i : Fin r, P.inequalityMultipliers lambda i * P.inequalityConstraint i x = 0 := by
      have hmain :
          P.objective x +
              (∑ i : Fin r, P.inequalityMultipliers lambda i * P.inequalityConstraint i x) +
                ∑ i : Fin (m - r),
                  P.equalityMultipliers lambda i * P.equalityConstraint i x =
            P.objective x := by
        simpa [BookOrdinaryConvexProgram.kuhnTuckerObjective] using hkuhn_eq_obj
      rw [heq_sum_zero, add_zero] at hmain
      linarith
    have hcomplementary :
        ∀ i : Fin r,
          P.inequalityMultipliers lambda i ≠ 0 → P.inequalityConstraint i x = 0 :=
      eq_zero_of_nonzero_weight
        (a := P.inequalityMultipliers lambda)
        (b := fun i => P.inequalityConstraint i x)
        hlambda_nonneg (fun i => hxFeas.2.1 i) hweighted_eq_zero
    refine ⟨hxC, ?_, ?_, ?_, hxFeas.2.2⟩
    · intro y
      by_cases hyC : y ∈ P.constraintSet
      · -- Inside `constraintSet`, both extended values are compared through the same infimum `v`.
        have hyInf :
            (v : EReal) ≤ ((P.kuhnTuckerObjective lambda y : ℝ) : EReal) := by
          rw [← hv]
          exact sInf_le ⟨y, hyC, rfl⟩
        calc
          P.extendedKuhnTuckerObjective lambda x
              = ((P.kuhnTuckerObjective lambda x : ℝ) : EReal) :=
                extendedKuhnTuckerObjective_of_mem P lambda
                  hxC
          _ = (v : EReal) := hkuhn_eq_v
          _ ≤ ((P.kuhnTuckerObjective lambda y : ℝ) : EReal) := hyInf
          _ = P.extendedKuhnTuckerObjective lambda y :=
            (extendedKuhnTuckerObjective_of_mem P lambda
              hyC).symm
      · -- Outside `constraintSet`, the extended objective is `⊤`.
        rw [extendedKuhnTuckerObjective_of_not_mem P lambda hyC]
        exact le_top
    · intro i hiZero
      exact hxFeas.2.1 i
    · intro i hiNonzero
      exact hcomplementary i hiNonzero

/-- A Kuhn–Tucker vector forces the ambient constraint set to be nonempty
because its weighted objective has finite infimum there. -/
theorem constraintSet_nonempty_of_kuhnTucker
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    (hKT : P.IsKuhnTuckerVector lambda) :
    P.constraintSet.Nonempty := by
  rcases hKT with ⟨_hlambda_nonneg, v, hv, _hopt⟩
  -- A finite `sInf` cannot come from the empty image set.
  by_contra hEmpty
  have hImageEmpty :
      ((fun x => ((P.kuhnTuckerObjective lambda x : ℝ) : EReal)) '' P.constraintSet) = ∅ := by
    simp [Set.not_nonempty_iff_eq_empty.mp hEmpty]
  rw [hImageEmpty, sInf_empty] at hv
  exact (EReal.coe_ne_top v) hv.symm

/-- A global minimizer of the extended objective for a Kuhn–Tucker vector lies in
the ambient set. Outside that set the objective is infinite, while the certificate guarantees
a finite comparison point. -/
theorem minimizer_mem_constraintSet
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    (xbar : Fin n → ℝ) (hKT : P.IsKuhnTuckerVector lambda)
    (hxbar_min :
      ∀ y : Fin n → ℝ,
        P.extendedKuhnTuckerObjective lambda xbar ≤ P.extendedKuhnTuckerObjective lambda y) :
    xbar ∈ P.constraintSet := by
  rcases constraintSet_nonempty_of_kuhnTucker P lambda hKT with ⟨y, hyC⟩
  -- Compare `xbar` to a point of finite extended objective value.
  have hxy := hxbar_min y
  by_contra hxbarC
  rw [extendedKuhnTuckerObjective_of_not_mem P lambda hxbarC,
    extendedKuhnTuckerObjective_of_mem P lambda hyC] at hxy
  exact (EReal.coe_lt_top (P.kuhnTuckerObjective lambda y)).not_ge hxy

/-- For a feasible point at most `ε` above the common finite value of the primal and
weighted objectives, the difference of the original and weighted objectives lies in `[0, ε]`
when all inequality multipliers are nonnegative. -/
private theorem gap_bounds_of_nearOptimal
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    {v ε : ℝ} {y : Fin n → ℝ}
    (hlambda_nonneg : ∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i)
    (hv :
      sInf ((fun x => ((P.kuhnTuckerObjective lambda x : ℝ) : EReal)) '' P.constraintSet) =
        (v : EReal))
    (hyFeasible : y ∈ P.feasibleSet)
    (hyNear : P.objective y ≤ v + ε) :
    0 ≤ P.objective y - P.kuhnTuckerObjective lambda y ∧
      P.objective y - P.kuhnTuckerObjective lambda y ≤ ε := by
  -- Feasibility makes the Kuhn--Tucker correction nonnegative because `h(y) ≤ f₀(y)`.
  have hkuhn_le_obj :
      P.kuhnTuckerObjective lambda y ≤ P.objective y :=
    kuhnTuckerObjective_le_of_feasible
      P lambda hyFeasible hlambda_nonneg
  -- The same feasible point also bounds the Kuhn--Tucker infimum from above by its finite value.
  have hv_le_hykuhn :
      v ≤ P.kuhnTuckerObjective lambda y := by
    have hyInf :
        (v : EReal) ≤ ((P.kuhnTuckerObjective lambda y : ℝ) : EReal) := by
      rw [← hv]
      exact sInf_le ⟨y, hyFeasible.1, rfl⟩
    exact EReal.coe_le_coe_iff.1 hyInf
  constructor
  · linarith
  · linarith

/-- When nonnegative inequality multipliers give the same finite weighted
infimum as the primal optimal value, there is a feasible sequence with objective error at
most `1 / (k + 1)` and a nonnegative weighted-objective gap bounded by the same error. -/
theorem exists_nearOptimalSequence_with_gap_bound
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ) {v : ℝ}
    (hlambda_nonneg : ∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i)
    (hv :
      sInf ((fun x => ((P.kuhnTuckerObjective lambda x : ℝ) : EReal)) '' P.constraintSet) =
        (v : EReal))
    (hopt : P.optimalValue = (v : EReal)) :
    ∃ xSeq : ℕ → (Fin n → ℝ),
      (∀ k : ℕ, xSeq k ∈ P.feasibleSet) ∧
      (∀ k : ℕ, P.objective (xSeq k) ≤ v + 1 / ((k : ℝ) + 1)) ∧
      (∀ k : ℕ, 0 ≤ P.objective (xSeq k) - P.kuhnTuckerObjective lambda (xSeq k)) ∧
      (∀ k : ℕ,
        P.objective (xSeq k) - P.kuhnTuckerObjective lambda (xSeq k) ≤
          1 / ((k : ℝ) + 1)) := by
  obtain ⟨xSeq, hxSeqFeas, hxSeqNear⟩ :=
    P.asOrdinaryConvexProgram.exists_nearOptimalSequence hopt
  -- Apply the pointwise gap estimate to each term of the near-optimal feasible sequence.
  refine ⟨xSeq, hxSeqFeas, hxSeqNear, ?_, ?_⟩
  · intro k
    exact
      (gap_bounds_of_nearOptimal
        P lambda hlambda_nonneg hv (hxSeqFeas k) (hxSeqNear k)).1
  · intro k
    exact
      (gap_bounds_of_nearOptimal
        P lambda hlambda_nonneg hv (hxSeqFeas k) (hxSeqNear k)).2

/-- If every global minimizer of the extended objective for a Kuhn–Tucker vector
equals `xbar`, every primal optimal solution equals `xbar`. -/
theorem optimalSolution_eq_of_unique_minimizer
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    (xbar : Fin n → ℝ) (hKT : P.IsKuhnTuckerVector lambda)
    (hunique :
      ∀ y : Fin n → ℝ,
        (∀ z : Fin n → ℝ,
          P.extendedKuhnTuckerObjective lambda y ≤ P.extendedKuhnTuckerObjective lambda z) →
        y = xbar) :
    ∀ y : Fin n → ℝ, P.IsOptimalSolution y → y = xbar := by
  intro y hyOptimal
  have hyLeft :
      y ∈
        {x |
          x ∈ P.constraintSet ∧
            (∀ z : Fin n → ℝ,
              P.extendedKuhnTuckerObjective lambda x ≤ P.extendedKuhnTuckerObjective lambda z) ∧
            (∀ i : Fin r,
              P.inequalityMultipliers lambda i = 0 → P.inequalityConstraint i x ≤ 0) ∧
            (∀ i : Fin r,
              P.inequalityMultipliers lambda i ≠ 0 → P.inequalityConstraint i x = 0) ∧
            (∀ i : Fin (m - r), P.equalityConstraint i x = 0)} := by
    -- Rewrite the optimality predicate using the minimizer-set equality to recover global minimality.
    rw [kuhnTuckerMinimizerSet_eq_optimalSolutionSet P lambda hKT]
    exact hyOptimal
  rcases hyLeft with ⟨_hyC, hyMin, _hyZero, _hyNonzero, _hyEq⟩
  exact hunique y hyMin

/-- A global minimizer lying in the ambient set realizes the finite infimum of the
weighted objective over that set. -/
theorem kuhnTuckerObjective_eq_infimum_of_minimizer
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    {v : ℝ} (xbar : Fin n → ℝ)
    (hv :
      sInf ((fun x => ((P.kuhnTuckerObjective lambda x : ℝ) : EReal)) '' P.constraintSet) =
        (v : EReal))
    (hxbarC : xbar ∈ P.constraintSet)
    (hxbar_min :
      ∀ y : Fin n → ℝ,
        P.extendedKuhnTuckerObjective lambda xbar ≤ P.extendedKuhnTuckerObjective lambda y)
    (hconstraint_nonempty : P.constraintSet.Nonempty) :
    ((P.kuhnTuckerObjective lambda xbar : ℝ) : EReal) = (v : EReal) := by
  -- Restrict the global minimizer comparison to the ambient constraint set.
  have hxbar_min_on_constraintSet :
      ∀ y ∈ P.constraintSet,
        P.kuhnTuckerObjective lambda xbar ≤ P.kuhnTuckerObjective lambda y := by
    intro y hyC
    have hxy := hxbar_min y
    rw [extendedKuhnTuckerObjective_of_mem P lambda hxbarC,
      extendedKuhnTuckerObjective_of_mem P lambda hyC] at hxy
    exact EReal.coe_le_coe_iff.1 hxy
  -- Compare `xbar` with the constraint-set infimum from both sides.
  apply le_antisymm
  · rw [← hv]
    refine le_csInf ?_ ?_
    · rcases hconstraint_nonempty with ⟨y, hyC⟩
      exact ⟨_, ⟨y, hyC, rfl⟩⟩
    · intro a ha
      rcases ha with ⟨y, hyC, rfl⟩
      exact EReal.coe_le_coe_iff.2 (hxbar_min_on_constraintSet y hyC)
  · rw [← hv]
    exact sInf_le ⟨xbar, hxbarC, rfl⟩

/-- For a Kuhn–Tucker vector, if every global minimizer of the extended weighted
objective equals `xbar` and a primal optimum exists, then `xbar` is the unique primal optimum. -/
theorem uniqueOptimalSolution_of_existsOptimalSolution
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ) (xbar : Fin n → ℝ)
    (hKT : P.IsKuhnTuckerVector lambda)
    (hunique :
      ∀ y : Fin n → ℝ,
        (∀ z : Fin n → ℝ,
          P.extendedKuhnTuckerObjective lambda y ≤ P.extendedKuhnTuckerObjective lambda z) →
        y = xbar) :
    (∃ y, P.IsOptimalSolution y) →
      P.IsOptimalSolution xbar ∧ ∀ y, P.IsOptimalSolution y → y = xbar := by
  rintro ⟨y, hy⟩
  have hoptimal_unique := P.optimalSolution_eq_of_unique_minimizer lambda xbar hKT hunique
  exact ⟨hoptimal_unique y hy ▸ hy, hoptimal_unique⟩

/-- A feasible point whose objective attains the primal optimal value is an optimal solution. -/
theorem isOptimalSolution_of_objective_eq_optimalValue
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {y : Fin n → ℝ}
    (hyFeasible : y ∈ P.feasibleSet)
    (hyValue : ((P.objective y : ℝ) : EReal) = P.optimalValue) :
    P.IsOptimalSolution y := by
  refine ⟨hyFeasible, ?_⟩
  intro z hzFeasible
  -- The optimal value is the infimum over all feasible objective values, so every feasible point
  -- has objective at least `P.optimalValue`.
  have hzLower :
      P.optimalValue ≤ ((P.objective z : ℝ) : EReal) := by
    rw [BookOrdinaryConvexProgram.optimalValue]
    exact sInf_le ⟨z, hzFeasible, rfl⟩
  have hy_le_hz :
      ((P.objective y : ℝ) : EReal) ≤ ((P.objective z : ℝ) : EReal) := by
    calc
      ((P.objective y : ℝ) : EReal) = P.optimalValue := hyValue
      _ ≤ ((P.objective z : ℝ) : EReal) := hzLower
  -- Comparing two finite real values in `EReal` gives the desired real inequality.
  exact EReal.coe_le_coe_iff.1 hy_le_hz

/-- Every optimal solution attains the primal optimal value. -/
theorem objective_eq_optimalValue_of_isOptimalSolution
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {y : Fin n → ℝ}
    (hyOptimal : P.IsOptimalSolution y) :
    ((P.objective y : ℝ) : EReal) = P.optimalValue := by
  rcases hyOptimal with ⟨hyFeasible, hyMin⟩
  -- Feasibility gives one side of the infimum comparison immediately.
  have hoptimal_le :
      P.optimalValue ≤ ((P.objective y : ℝ) : EReal) := by
    rw [BookOrdinaryConvexProgram.optimalValue]
    exact sInf_le ⟨y, hyFeasible, rfl⟩
  -- Optimality makes `P.objective y` a lower bound for every feasible objective value.
  have hobjective_le :
      ((P.objective y : ℝ) : EReal) ≤ P.optimalValue := by
    rw [BookOrdinaryConvexProgram.optimalValue]
    refine le_sInf ?_
    rintro _ ⟨z, hzFeasible, rfl⟩
    exact EReal.coe_le_coe_iff.2 (hyMin z hzFeasible)
  exact le_antisymm hobjective_le hoptimal_le

/-- A primal optimal solution exists exactly when a feasible point attains the primal
optimal value. -/
theorem existsOptimalSolution_iff_attainsOptimalValue
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) :
    (∃ y, P.IsOptimalSolution y) ↔
      ∃ y, y ∈ P.feasibleSet ∧ ((P.objective y : ℝ) : EReal) = P.optimalValue := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, hy.1, P.objective_eq_optimalValue_of_isOptimalSolution hy⟩
  · rintro ⟨y, hyFeasible, hyValue⟩
    exact ⟨y, P.isOptimalSolution_of_objective_eq_optimalValue hyFeasible hyValue⟩

/-- For a Kuhn–Tucker vector, a global minimizer of the extended weighted objective lies
in the ambient set and has extended weighted value equal to the primal optimal value. -/
theorem minimizer_mem_and_extendedObjective_eq_optimalValue
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ) (xbar : Fin n → ℝ)
    (hKT : P.IsKuhnTuckerVector lambda)
    (hxbar_min :
      ∀ y : Fin n → ℝ,
        P.extendedKuhnTuckerObjective lambda xbar ≤ P.extendedKuhnTuckerObjective lambda y) :
    xbar ∈ P.constraintSet ∧
      P.extendedKuhnTuckerObjective lambda xbar = P.optimalValue := by
  rcases hKT with ⟨hlambda_nonneg, v, hv, hopt⟩
  have hKT' : P.IsKuhnTuckerVector lambda := ⟨hlambda_nonneg, v, hv, hopt⟩
  -- Global minimality and the finite Kuhn--Tucker value force `xbar` into `constraintSet`.
  have hxbarC : xbar ∈ P.constraintSet :=
    BookOrdinaryConvexProgram.minimizer_mem_constraintSet P lambda xbar hKT' hxbar_min
  have hconstraint_nonempty : P.constraintSet.Nonempty :=
    BookOrdinaryConvexProgram.constraintSet_nonempty_of_kuhnTucker P lambda hKT'
  -- Once `xbar` is in `constraintSet`, its finite Kuhn--Tucker value is exactly `v`.
  have hxbar_kuhn_eq_v :
      ((P.kuhnTuckerObjective lambda xbar : ℝ) : EReal) = (v : EReal) :=
    BookOrdinaryConvexProgram.kuhnTuckerObjective_eq_infimum_of_minimizer
      P lambda xbar hv hxbarC hxbar_min hconstraint_nonempty
  refine ⟨hxbarC, ?_⟩
  -- Rewriting the extended objective on `constraintSet` identifies its value with `P.optimalValue`.
  calc
    P.extendedKuhnTuckerObjective lambda xbar =
        ((P.kuhnTuckerObjective lambda xbar : ℝ) : EReal) :=
      BookOrdinaryConvexProgram.extendedKuhnTuckerObjective_of_mem P lambda hxbarC
    _ = (v : EReal) := hxbar_kuhn_eq_v
    _ = P.optimalValue := hopt.symm

end BookOrdinaryConvexProgram
