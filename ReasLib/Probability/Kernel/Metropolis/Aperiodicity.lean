/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Metropolis
public import ReasLib.Probability.Kernel.Period.Irreducible

/-!
# Irreducibility and aperiodicity of Metropolis kernels

An irreducible stochastic proposal with symmetric support gives an
irreducible Metropolis kernel when every target singleton has positive mass.
The Metropolis kernel is aperiodic if the proposal is aperiodic or fails
to be reversible for the target. In the latter case, a positive holding
probability at some state forces period one by irreducibility.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 18.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

universe u

namespace ProbabilityTheory

variable {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]

variable (π : ProbabilityMeasure E) (q : E → E → ℝ≥0∞)
variable (hq : IsStochasticMatrix q)
variable (hπ_pos : ∀ x : E, 0 < (π : Measure E) ({x} : Set E))
variable (h_support_symm : ∀ x y : E, 0 < q x y ↔ 0 < q y x)
variable [Kernel.IsIrreducible (Measure.count : Measure E) (discreteMatrixKernel q)]

include hq in
omit [Kernel.IsIrreducible (Measure.count : Measure E) (discreteMatrixKernel q)] in
/-- If every Metropolis holding mass vanishes for a stochastic proposal, the Metropolis
matrix agrees pointwise with the proposal matrix. -/
private theorem metropolisMatrix_eq_proposal_of_zero_diag [hCountable : Countable E]
    (hdiag : ∀ x : E, metropolisKernel π q x ({x} : Set E) = 0) :
    metropolisMatrix (fun z : E ↦ (π : Measure E) ({z} : Set E)) q = q := by
  classical
  let w : E → ℝ≥0∞ := fun z : E ↦ (π : Measure E) ({z} : Set E)
  funext x y
  have hdiag_matrix : metropolisMatrix w q x x = 0 := by
    rw [← metropolisKernel_apply_singleton
      (π := π) (q := q) (x := x) (y := x)]
    simpa [w] using hdiag x
  let f : E → ℝ≥0∞ := fun z ↦ ite (z = x) 0 (metropolisMatrix w q x z)
  let g : E → ℝ≥0∞ := fun z ↦ ite (z = x) 0 (q x z)
  have hmet_row : ∑' z : E, metropolisMatrix w q x z = 1 :=
    metropolisMatrix_isStochasticMatrix w q hq x
  have hq_row : ∑' z : E, q x z = 1 := hq x
  have hmet_offdiag : ∑' z : E, f z = 1 := by
    have hsplit := (ENNReal.tsum_eq_add_tsum_ite (f := fun z : E ↦ metropolisMatrix w q x z) x).symm
    simpa [f, hdiag_matrix, hmet_row] using hsplit
  have hfg : ∀ z : E, f z ≤ g z := by
    intro z
    by_cases hzx : z = x
    · simp [f, g, hzx]
    · have hxz : x ≠ z := fun hxz ↦ hzx hxz.symm
      simp only [f, g, ite_eq_right hzx]
      rw [metropolisMatrix_apply_offDiag (π := w) (q := q) hxz]
      exact metropolisOffDiagonalEntry_le_proposal w q x z
  have hq_offdiag_le : ∑' z : E, g z ≤ 1 := by
    calc
      ∑' z : E, g z ≤ q x x + ∑' z : E, g z := by
        exact le_add_of_nonneg_left (show 0 ≤ q x x by simp)
      _ = ∑' z : E, q x z := by
            simpa [g, add_comm] using
              (ENNReal.tsum_eq_add_tsum_ite (f := fun z : E ↦ q x z) x).symm
      _ = 1 := hq_row
  have hq_offdiag_eq : ∑' z : E, g z = 1 := by
    refine le_antisymm hq_offdiag_le ?_
    simpa [hmet_offdiag] using (ENNReal.tsum_le_tsum hfg)
  have hqxx_zero : q x x = 0 := by
    have hsplit := (ENNReal.tsum_eq_add_tsum_ite (f := fun z : E ↦ q x z) x).symm
    have hsum : q x x + ∑' z : E, g z = 1 := by
      simpa [g, hq_row, add_comm] using hsplit
    simpa [hq_offdiag_eq] using hsum
  by_cases hxy : x = y
  · subst hxy
    simpa [hdiag_matrix, hqxx_zero]
  · have hle : metropolisMatrix w q x y ≤ q x y := by
      rw [metropolisMatrix_apply_offDiag (π := w) (q := q) hxy]
      exact metropolisOffDiagonalEntry_le_proposal w q x y
    have hnot_lt : ¬ metropolisMatrix w q x y < q x y := by
      intro hlt
      have hyx : y ≠ x := fun hyx ↦ hxy hyx.symm
      have hy_lt : f y < g y := by
        simpa [f, g, hyx] using hlt
      have hsum_lt :
          ∑' z : E, f z < ∑' z : E, g z :=
        ENNReal.tsum_lt_tsum (by simp [hmet_offdiag]) hfg hy_lt
      simp [hmet_offdiag, hq_offdiag_eq] at hsum_lt
    exact le_antisymm hle (le_of_not_gt hnot_lt)

include hq hπ_pos h_support_symm

-- Proof sketch: use the support symmetry hypothesis to show that every positive-probability
-- proposal edge for `q` remains a positive-probability Metropolis edge, because the acceptance
-- factor is strictly positive once the singleton masses of `π` are positive. Any positive
-- counting-measure set reachable from an irreducible proposal kernel is therefore still reachable
-- for the Metropolis kernel.
/-- A stochastic proposal irreducible with respect to counting measure yields a Metropolis
kernel irreducible with respect to counting measure if the proposal support is symmetric
and all target singleton masses are strictly positive. -/
theorem metropolisKernel_isIrreducible_of_irreducible_proposal :
    Kernel.IsIrreducible (Measure.count : Measure E) (metropolisKernel π q) := by
  classical
  have hCountable : Countable E := @Kernel.countable_of_count_irreducible E _ _
    (discreteMatrixKernel q) (discreteMatrixKernel_isMarkovKernel q hq) inferInstance
  constructor
  intro A hA hApos x
  obtain ⟨y, hyA⟩ : A.Nonempty := by
    exact MeasureTheory.nonempty_of_measure_ne_zero
      (μ := Measure.count) (ne_of_gt hApos)
  have hy_pos : (Measure.count : Measure E) ({y} : Set E) > 0 := by simp
  let hirr : Kernel.IsIrreducible (Measure.count : Measure E) (discreteMatrixKernel q) :=
    inferInstance
  rcases hirr.irreducible (MeasurableSet.singleton y) hy_pos x with
    ⟨n, hn⟩
  have hn_met :
      0 < ((metropolisKernel π q) ^ n) x ({y} : Set E) :=
    @Kernel.pos_pow_singleton_of_pos_singleton E _ _ hCountable
      (discreteMatrixKernel q) (metropolisKernel π q)
      (fun ⦃_ _⦄ h ↦ metropolisKernel_pos_of_proposalKernel_pos π q hq hπ_pos h_support_symm h)
      n x y hn
  -- Proof comment: reach a positive singleton first and then enlarge the target from `{y}` to `A`.
  refine ⟨n, lt_of_lt_of_le hn_met ?_⟩
  exact measure_mono (Set.singleton_subset_iff.mpr hyA)

omit [Kernel.IsIrreducible (Measure.count : Measure E) (discreteMatrixKernel q)] in
/-- Period one at a state transfers from a stochastic proposal with symmetric support
to the Metropolis kernel at that state when all target singleton masses are positive. -/
private theorem metropolisStatePeriodOne_of_proposalStatePeriodOne
    [hCountable : Countable E]
    (x : E) (hx_period_q : statePeriod (discreteMatrixKernel q) x = 1) :
    statePeriod (metropolisKernel π q) x = 1 := by
  rcases eventually_mul_statePeriod_mem_positiveTransitionStepSet
      (κ := discreteMatrixKernel q) x with ⟨n₀, hn₀⟩
  have hret₀_q :
      0 < ((discreteMatrixKernel q) ^ n₀) x ({x} : Set E) := by
    -- Proof comment: period `1` gives a positive return at the first eventual multiple.
    simpa [hx_period_q, mem_positiveTransitionStepSet_iff] using hn₀ le_rfl
  have hret₁_q :
      0 < ((discreteMatrixKernel q) ^ (n₀ + 1)) x ({x} : Set E) := by
    -- Proof comment: the next multiple gives a second positive return time one step later.
    simpa [hx_period_q, mem_positiveTransitionStepSet_iff] using hn₀ (Nat.le_succ n₀)
  have hret₀_met :
      n₀ ∈ positiveTransitionStepSet (metropolisKernel π q) x x := by
    -- Proof comment: transport the positive `n₀`-step singleton return through the Metropolis
    -- kernel power comparison.
    rw [mem_positiveTransitionStepSet_iff]
    exact Kernel.pos_pow_singleton_of_pos_singleton (discreteMatrixKernel q) (metropolisKernel π q)
      (fun ⦃_ _⦄ h ↦ metropolisKernel_pos_of_proposalKernel_pos π q hq hπ_pos h_support_symm h) hret₀_q
  have hret₁_met :
      n₀ + 1 ∈ positiveTransitionStepSet (metropolisKernel π q) x x := by
    -- Proof comment: the same transport works for the consecutive return time `n₀ + 1`.
    rw [mem_positiveTransitionStepSet_iff]
    exact Kernel.pos_pow_singleton_of_pos_singleton (discreteMatrixKernel q) (metropolisKernel π q)
      (fun ⦃_ _⦄ h ↦ metropolisKernel_pos_of_proposalKernel_pos π q hq hπ_pos h_support_symm h) hret₁_q
  have hdvd₀ :
      statePeriod (metropolisKernel π q) x ∣ n₀ :=
    statePeriod_dvd_of_mem_positiveTransitionStepSet (metropolisKernel π q) x hret₀_met
  have hdvd₁ :
      statePeriod (metropolisKernel π q) x ∣ n₀ + 1 :=
    statePeriod_dvd_of_mem_positiveTransitionStepSet (metropolisKernel π q) x hret₁_met
  have hdvd_one : statePeriod (metropolisKernel π q) x ∣ 1 := by
    -- Proof comment: divisibility of two consecutive return times forces the period to divide `1`.
    simpa using Nat.dvd_sub hdvd₁ hdvd₀
  exact Nat.eq_one_of_dvd_one hdvd_one

/-- If all Metropolis holding masses vanish, the proposal kernel is reversible with respect
to the target, assuming a stochastic counting-measure-irreducible proposal with symmetric
support and strictly positive target singleton masses. -/
theorem proposalReversible_of_zeroMetropolisDiagonal
    (hdiag : ∀ x : E, metropolisKernel π q x ({x} : Set E) = 0) :
    Kernel.IsReversible (discreteMatrixKernel q) (π : Measure E) := by
  have hCountable : Countable E := @Kernel.countable_of_count_irreducible E _ _
    (discreteMatrixKernel q) (discreteMatrixKernel_isMarkovKernel q hq) inferInstance
  have hmatrix_eq :
      metropolisMatrix (fun z : E ↦ (π : Measure E) ({z} : Set E)) q = q :=
    metropolisMatrix_eq_proposal_of_zero_diag
      (π := π) (q := q) (hq := hq) (hCountable := hCountable) hdiag
  -- Proof comment: vanishing Metropolis diagonals force the whole Metropolis matrix back to the
  -- proposal matrix, so reversibility of the Metropolis kernel transfers directly to the proposal.
  simpa [metropolisKernel_def, hmatrix_eq] using
    (@metropolisKernel_isReversible E _ _ hCountable π q hq hπ_pos h_support_symm)

/-- An aperiodic stochastic proposal irreducible with respect to counting measure gives an
aperiodic Metropolis kernel when the proposal has symmetric support and the target
has strictly positive singleton masses. -/
theorem metropolisKernel_isAperiodic_of_proposalAperiodic
    (haperiodic : IsAperiodic (discreteMatrixKernel q)) :
    IsAperiodic (metropolisKernel π q) := by
  have hCountable : Countable E := @Kernel.countable_of_count_irreducible E _ _
    (discreteMatrixKernel q) (discreteMatrixKernel_isMarkovKernel q hq) inferInstance
  rw [isAperiodic_iff_hasPeriod_one] at haperiodic
  rw [isAperiodic_iff_hasPeriod_one]
  intro x
  -- Proof comment: the proposal branch closes pointwise through the period-transport lemma that
  -- preserves singleton return positivity under the Metropolis acceptance step.
  exact metropolisStatePeriodOne_of_proposalStatePeriodOne
    (π := π) (q := q) (hq := hq) (hπ_pos := hπ_pos)
    (h_support_symm := h_support_symm) (hCountable := hCountable) x (haperiodic x)

/-- A stochastic proposal irreducible with respect to counting measure that fails to be
reversible for the target gives an aperiodic Metropolis kernel when the proposal has
symmetric support and the target has strictly positive singleton masses. -/
theorem metropolisKernel_isAperiodic_of_notProposalReversible
    (hnonreversible : ¬ Kernel.IsReversible (discreteMatrixKernel q) (π : Measure E)) :
    IsAperiodic (metropolisKernel π q) := by
  have hirr : Kernel.IsIrreducible (Measure.count : Measure E) (metropolisKernel π q) :=
    metropolisKernel_isIrreducible_of_irreducible_proposal
      (π := π) (q := q) (hq := hq) (hπ_pos := hπ_pos)
      (h_support_symm := h_support_symm)
  have hloop : ∃ x : E, 0 < metropolisKernel π q x ({x} : Set E) := by
    classical
    by_contra hnone
    have hdiag : ∀ x : E, metropolisKernel π q x ({x} : Set E) = 0 := by
      intro x
      exact le_antisymm (le_of_not_gt (fun hx ↦ hnone ⟨x, hx⟩)) bot_le
    have hproposal_reversible :
        Kernel.IsReversible (discreteMatrixKernel q) (π : Measure E) :=
      proposalReversible_of_zeroMetropolisDiagonal
        (π := π) (q := q) (hq := hq) (hπ_pos := hπ_pos)
        (h_support_symm := h_support_symm) hdiag
    exact hnonreversible hproposal_reversible
  -- Proof comment: once a positive self-loop exists, irreducibility upgrades it to period `1`
  -- everywhere by the generic self-loop criterion.
  exact @isAperiodic_of_irreducible_existsPositiveSelfLoop E _ _ (metropolisKernel π q)
    (metropolisKernel_isMarkovKernel π q hq) hirr hloop

/-- For a stochastic proposal irreducible with respect to counting measure and with symmetric
support, and a target probability measure with strictly positive singleton masses, the Metropolis
kernel is aperiodic if the proposal is aperiodic or fails to be reversible with respect to the
target. -/
theorem metropolisKernel_isAperiodic_of_aperiodic_or_not_reversible
    (haperiodic_or_nonreversible :
      IsAperiodic (discreteMatrixKernel q) ∨
        ¬ Kernel.IsReversible (discreteMatrixKernel q) (π : Measure E)) :
    IsAperiodic (metropolisKernel π q) := by
  rcases haperiodic_or_nonreversible with haperiodic | hnonreversible
  · exact metropolisKernel_isAperiodic_of_proposalAperiodic
      (π := π) (q := q) (hq := hq) (hπ_pos := hπ_pos)
      (h_support_symm := h_support_symm) haperiodic
  · exact metropolisKernel_isAperiodic_of_notProposalReversible
      (π := π) (q := q) (hq := hq) (hπ_pos := hπ_pos)
      (h_support_symm := h_support_symm) hnonreversible

end ProbabilityTheory
