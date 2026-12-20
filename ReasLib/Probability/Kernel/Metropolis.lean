/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ReasLib.Probability.Kernel.Matrix.Reversibility
public import ReasLib.Probability.TransitionMatrix

/-!
# Metropolis transition matrices and kernels

The Metropolis construction multiplies each off-diagonal proposal weight by a
truncated ratio of reverse to forward target-weighted proposal weights. The unused
row mass becomes a holding probability. A stochastic proposal yields a stochastic
matrix and hence a Markov kernel on a discrete state space.

For a proposal with symmetric support and a target with positive singleton masses,
the matrix satisfies detailed balance. On a countable discrete space the
corresponding kernel is reversible with respect to the target distribution.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 18.
-/

public section

open MeasureTheory
open scoped ENNReal

universe u

namespace ProbabilityTheory

variable {E : Type u}

/-- The off-diagonal Metropolis transition weight from `x` to `y`. It is zero on the diagonal and
vanishes whenever the proposal matrix has zero mass from `x` to `y`. -/
@[expose] noncomputable def metropolisOffDiagonalEntry (π : E → ℝ≥0∞) (q : E → E → ℝ≥0∞) (x y : E) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (x = y) (Classical.decEq E x y) 0
    (if q x y = 0 then 0 else q x y * min 1 (π y * q y x / (π x * q x y)))

/-- The Metropolis matrix of the proposal matrix `q` and weight function `π` is
obtained by assigning the off-diagonal transition weight
`q(x, y) * min (1, π(y) q(y, x) / (π(x) q(x, y)))` and putting the remaining row mass on the
diagonal. -/
@[expose] noncomputable def metropolisMatrix (π : E → ℝ≥0∞) (q : E → E → ℝ≥0∞) : E → E → ℝ≥0∞ :=
  fun x y ↦
    @ite ℝ≥0∞ (x = y) (Classical.decEq E x y)
      (1 - ∑' z : E, metropolisOffDiagonalEntry π q x z)
      (metropolisOffDiagonalEntry π q x y)

/-- Away from the diagonal, `metropolisMatrix` is exactly the
off-diagonal Metropolis entry. -/
theorem metropolisMatrix_apply_offDiag
    (π : E → ℝ≥0∞) (q : E → E → ℝ≥0∞) {x y : E} (hxy : x ≠ y) :
    metropolisMatrix π q x y = metropolisOffDiagonalEntry π q x y := by
  -- Off the diagonal, the outer branch of `metropolisMatrix` immediately selects the
  -- off-diagonal Metropolis weight.
  simp [metropolisMatrix, hxy]

-- Proof sketch: unfold `metropolisMatrix`; off the diagonal the outer `if` chooses the
-- off-diagonal branch, and the hypothesis `q x y = 0` then forces the remaining branch of
-- `metropolisOffDiagonalEntry` to be `0`.
/-- If `x ≠ y` and the proposal matrix gives zero mass to `y`, then the Metropolis matrix also has
zero transition mass from `x` to `y`. -/
theorem metropolisMatrix_apply_offDiag_of_eq_zero
    (π : E → ℝ≥0∞) (q : E → E → ℝ≥0∞) {x y : E} (hxy : x ≠ y) (hq : q x y = 0) :
    metropolisMatrix π q x y = 0 := by
  -- First move to the stable off-diagonal API, then simplify the zero-proposal branch.
  rw [metropolisMatrix_apply_offDiag π q hxy]
  simp [metropolisOffDiagonalEntry, hxy, hq]

-- Proof sketch: unfold `metropolisMatrix`; off the diagonal the value is the off-diagonal
-- Metropolis entry, and the positivity hypothesis rules out the zero-proposal branch, leaving the
-- acceptance-factor formula.
/-- If `x ≠ y` and the proposal matrix gives positive mass to `y`, then the off-diagonal
Metropolis entry is the proposal mass times the usual acceptance factor. -/
theorem metropolisMatrix_apply_offDiag_of_pos
    (π : E → ℝ≥0∞) (q : E → E → ℝ≥0∞) {x y : E} (hxy : x ≠ y) (hq : 0 < q x y) :
    metropolisMatrix π q x y =
      q x y * min 1 (π y * q y x / (π x * q x y)) := by
  -- The positive proposal mass removes the zero branch in `metropolisOffDiagonalEntry`.
  rw [metropolisMatrix_apply_offDiag π q hxy]
  simp [metropolisOffDiagonalEntry, hxy, ne_of_gt hq]

-- Proof sketch: unfold `metropolisMatrix`; on the diagonal the outer `if` chooses the branch that
-- subtracts the total off-diagonal Metropolis mass from `1`.
/-- The diagonal entry of the Metropolis matrix is the remaining row mass after all off-diagonal
Metropolis transitions from `x` have been accounted for. -/
theorem metropolisMatrix_apply_diag
    (π : E → ℝ≥0∞) (q : E → E → ℝ≥0∞) (x : E) :
    metropolisMatrix π q x x = 1 - ∑' z : E, metropolisOffDiagonalEntry π q x z := by
  -- On the diagonal, `metropolisMatrix` is defined to be the remaining row mass.
  simp [metropolisMatrix]

/-- Each off-diagonal Metropolis weight is bounded above by the
corresponding proposal mass. -/
theorem metropolisOffDiagonalEntry_le_proposal
    (π : E → ℝ≥0∞) (q : E → E → ℝ≥0∞) (x y : E) :
    metropolisOffDiagonalEntry π q x y ≤ q x y := by
  -- Split according to the diagonal case and the zero-proposal case; the only remaining branch
  -- uses `min 1 _ ≤ 1`.
  by_cases hxy : x = y
  · simp [metropolisOffDiagonalEntry, hxy]
  · by_cases hqxy : q x y = 0
    · simp [metropolisOffDiagonalEntry, hxy, hqxy]
    · rw [metropolisOffDiagonalEntry, ite_eq_right hxy, ite_eq_right hqxy]
      calc
        q x y * min 1 (π y * q y x / (π x * q x y)) ≤ q x y * 1 := by
          exact mul_le_mul_right (min_le_left _ _) (q x y)
        _ = q x y := by simp

-- Proof sketch: for each row `x`, every off-diagonal Metropolis weight is bounded by the
-- corresponding proposal weight `q x y`, so the off-diagonal row sum is at most `1` because `q`
-- is stochastic. The diagonal entry was defined as the remaining mass `1 - ∑' y,
-- metropolisOffDiagonalEntry π q x y`, hence the total row sum is exactly `1`.
/-- If the proposal matrix `q` is stochastic, then the Metropolis matrix built from `q` and `π`
is again stochastic. -/
theorem metropolisMatrix_isStochasticMatrix
    (π : E → ℝ≥0∞) (q : E → E → ℝ≥0∞) (hq : IsStochasticMatrix q) :
    IsStochasticMatrix (metropolisMatrix π q) := by
  classical
  intro x
  let S : ℝ≥0∞ := ∑' z : E, metropolisOffDiagonalEntry π q x z
  have hS_le_one : S ≤ 1 := by
    calc
      S ≤ ∑' z : E, q x z :=
        ENNReal.tsum_le_tsum fun z ↦ metropolisOffDiagonalEntry_le_proposal π q x z
      _ = 1 := hq x
  have hOffDiagSum :
      (∑' y : E, ite (y = x) 0 (metropolisMatrix π q x y)) = S := by
    -- The row with its diagonal removed is the row of off-diagonal weights.
    refine tsum_congr fun y ↦ ?_
    by_cases hy : y = x
    · simp [hy, metropolisOffDiagonalEntry]
    · rw [ite_eq_right hy, metropolisMatrix_apply_offDiag π q (Ne.symm hy)]
  calc
    (∑' y : E, metropolisMatrix π q x y) =
        metropolisMatrix π q x x + (∑' y : E, ite (y = x) 0 (metropolisMatrix π q x y)) :=
      ENNReal.tsum_eq_add_tsum_ite x
    _ = (1 - S) + S := by
      rw [metropolisMatrix_apply_diag, hOffDiagSum]
    _ = 1 := tsub_add_cancel_of_le hS_le_one

/-- A positive diagonal entry of a stochastic proposal matrix gives a positive
Metropolis diagonal entry, by the bound on the off-diagonal row sum. -/
private theorem metropolisDiagonal_pos_of_proposalDiagonal_pos
    [MeasurableSpace E]
    (π : ProbabilityMeasure E) (q : E → E → ℝ≥0∞)
    (hq : IsStochasticMatrix q)
    (x : E) (hxx : 0 < q x x) :
    0 <
      metropolisMatrix
        (fun z : E ↦ (π : Measure E) ({z} : Set E)) q x x := by
  classical
  let w : E → ℝ≥0∞ := fun z : E ↦ (π : Measure E) ({z} : Set E)
  set S : ℝ≥0∞ := ∑' z : E, metropolisOffDiagonalEntry w q x z
  set T : ℝ≥0∞ := ∑' z : E, ite (z = x) 0 (q x z)
  have hqxx_le_one : q x x ≤ 1 := by
    calc
      q x x ≤ ∑' z : E, q x z := ENNReal.le_tsum x
      _ = 1 := hq x
  have hS_le_T : S ≤ T := by
    -- Proof comment: every off-diagonal Metropolis entry is bounded by the corresponding proposal
    -- entry, while the diagonal term is zero in both sums.
    refine ENNReal.tsum_le_tsum ?_
    intro z
    by_cases hz : z = x
    · simp [hz, metropolisOffDiagonalEntry]
    · calc
        metropolisOffDiagonalEntry w q x z ≤ q x z :=
          metropolisOffDiagonalEntry_le_proposal w q x z
        _ = ite (z = x) 0 (q x z) := by simp [hz]
  have hT_add : T + q x x = 1 := by
    calc
      T + q x x = q x x + T := by rw [add_comm]
      _ = ∑' z : E, q x z := by
            simpa [T] using (ENNReal.tsum_eq_add_tsum_ite (f := fun z : E ↦ q x z) x).symm
      _ = 1 := hq x
  have hT_le_one : T ≤ 1 := by
    calc
      T ≤ T + q x x := by
        exact le_add_of_nonneg_right zero_le
      _ = 1 := hT_add
  have hT_ne_one : T ≠ 1 := by
    intro hT_one
    have hqxx_zero : q x x = 0 := by
      simpa [hT_one] using hT_add
    exact (ne_of_gt hxx) hqxx_zero
  have hT_lt_one : T < 1 := by
    exact lt_of_le_of_ne hT_le_one hT_ne_one
  have hS_lt_one : S < 1 := lt_of_le_of_lt hS_le_T hT_lt_one
  -- Proof comment: the Metropolis diagonal is the remaining row mass after the off-diagonal sum.
  rw [metropolisMatrix_apply_diag]
  simpa [S] using (tsub_pos_iff_lt.mpr hS_lt_one)

/-- For a stochastic proposal with symmetric support and strictly positive target singleton
masses, the Metropolis matrix has exactly the same positive off-diagonal entries. -/
private theorem metropolisMatrix_apply_offDiag_pos_iff
    [MeasurableSpace E]
    (π : ProbabilityMeasure E) (q : E → E → ℝ≥0∞)
    (hq : IsStochasticMatrix q)
    (hπ_pos : ∀ x : E, 0 < (π : Measure E) ({x} : Set E))
    (h_support_symm : ∀ x y : E, 0 < q x y ↔ 0 < q y x)
    {x y : E} (hxy : x ≠ y) :
    0 <
      metropolisMatrix
        (fun z : E ↦ (π : Measure E) ({z} : Set E)) q x y ↔
      0 < q x y := by
  constructor
  · intro hmet
    by_cases hqxy : q x y = 0
    · -- Proof comment: if the proposal edge vanishes, the off-diagonal Metropolis edge vanishes
      -- as well, contradicting the assumed positivity.
      have : False := by
        simp [metropolisMatrix_apply_offDiag_of_eq_zero
          (π := fun z : E ↦ (π : Measure E) ({z} : Set E)) (q := q) hxy hqxy] at hmet
      exact False.elim this
    · exact pos_iff_ne_zero.mpr hqxy
  · intro hqxy
    let w : E → ℝ≥0∞ := fun z : E ↦ (π : Measure E) ({z} : Set E)
    have hwx_lt_top : w x < ∞ := by
      calc
        w x ≤ (π : Measure E) Set.univ := by
          exact measure_mono (by simp)
        _ = 1 := by simp
        _ < ∞ := ENNReal.one_lt_top
    have hqxy_le_one : q x y ≤ 1 := by
      calc
        q x y ≤ ∑' z : E, q x z := ENNReal.le_tsum y
        _ = 1 := hq x
    have hqxy_lt_top : q x y < ∞ :=
      lt_of_le_of_lt hqxy_le_one ENNReal.one_lt_top
    have hqyx_pos : 0 < q y x := (h_support_symm x y).mp hqxy
    have hratio_pos :
        0 < w y * q y x / (w x * q x y) := by
      have hnum_pos : 0 < w y * q y x :=
        ENNReal.mul_pos (hπ_pos y).ne' hqyx_pos.ne'
      have hden_lt_top : w x * q x y < ∞ :=
        ENNReal.mul_lt_top hwx_lt_top hqxy_lt_top
      exact ENNReal.div_pos_iff.2 ⟨hnum_pos.ne', hden_lt_top.ne⟩
    have hmin_pos : 0 < min 1 (w y * q y x / (w x * q x y)) :=
      lt_min (by simp) hratio_pos
    -- Proof comment: once the proposal edge is positive, the acceptance factor is positive too,
    -- so the Metropolis off-diagonal mass is positive.
    rw [metropolisMatrix_apply_offDiag_of_pos (π := w) (q := q) hxy hqxy]
    exact ENNReal.mul_pos hqxy.ne' hmin_pos.ne'

/-- For positive finite `a`, the weighted acceptance factor `a * min 1 (b / a)`
equals `min a b`. -/
private theorem mul_min_one_div_eq_min
    {a b : ℝ≥0∞} (ha_pos : 0 < a) (ha_lt_top : a < ∞) :
    a * min 1 (b / a) = min a b := by
  -- Proof comment: distribute `a` over the minimum and then cancel the `a` in the quotient term.
  rw [mul_min_of_nonneg _ _ ha_pos.le, mul_one, ENNReal.mul_div_cancel ha_pos.ne' ha_lt_top.ne]

/-- For a stochastic proposal with symmetric support and strictly positive target singleton
masses, the Metropolis matrix satisfies detailed balance with respect to those masses. -/
theorem metropolisMatrix_detailedBalance
    [MeasurableSpace E]
    (π : ProbabilityMeasure E) (q : E → E → ℝ≥0∞)
    (hq : IsStochasticMatrix q)
    (hπ_pos : ∀ x : E, 0 < (π : Measure E) ({x} : Set E))
    (h_support_symm : ∀ x y : E, 0 < q x y ↔ 0 < q y x)
    (x y : E) :
    metropolisMatrix (fun z : E ↦ (π : Measure E) ({z} : Set E)) q x y *
        (π : Measure E) ({x} : Set E) =
      metropolisMatrix (fun z : E ↦ (π : Measure E) ({z} : Set E)) q y x *
        (π : Measure E) ({y} : Set E) := by
  classical
  let w : E → ℝ≥0∞ := fun z : E ↦ (π : Measure E) ({z} : Set E)
  by_cases hxy : x = y
  · subst hxy
    rfl
  · have hyx : y ≠ x := fun hyx ↦ hxy hyx.symm
    by_cases hqxy : q x y = 0
    · have hqyx : q y x = 0 := by
        by_contra hqyx
        have hqyx_pos : 0 < q y x := pos_iff_ne_zero.mpr hqyx
        have hqxy_pos : 0 < q x y := (h_support_symm x y).mpr hqyx_pos
        exact hqxy_pos.ne' hqxy
      -- Proof comment: if the proposal edge vanishes in one direction, support symmetry forces it
      -- to vanish in the other direction as well, so both weighted entries are zero.
      rw [metropolisMatrix_apply_offDiag_of_eq_zero (π := w) (q := q) hxy hqxy]
      rw [metropolisMatrix_apply_offDiag_of_eq_zero (π := w) (q := q) hyx hqyx]
      simp
    · have hqxy_pos : 0 < q x y := pos_iff_ne_zero.mpr hqxy
      have hqyx_pos : 0 < q y x := (h_support_symm x y).mp hqxy_pos
      have hwx_lt_top : w x < ∞ := by
        calc
          w x ≤ (π : Measure E) Set.univ := by
            exact measure_mono (by simp)
          _ = 1 := by simp
          _ < ∞ := ENNReal.one_lt_top
      have hwy_lt_top : w y < ∞ := by
        calc
          w y ≤ (π : Measure E) Set.univ := by
            exact measure_mono (by simp)
          _ = 1 := by simp
          _ < ∞ := ENNReal.one_lt_top
      have hqxy_lt_top : q x y < ∞ := by
        calc
          q x y ≤ ∑' z : E, q x z := ENNReal.le_tsum y
          _ = 1 := hq x
          _ < ∞ := ENNReal.one_lt_top
      have hqyx_lt_top : q y x < ∞ := by
        calc
          q y x ≤ ∑' z : E, q y z := ENNReal.le_tsum x
          _ = 1 := hq y
          _ < ∞ := ENNReal.one_lt_top
      have ha_pos : 0 < w x * q x y := ENNReal.mul_pos (hπ_pos x).ne' hqxy
      have hb_pos : 0 < w y * q y x := ENNReal.mul_pos (hπ_pos y).ne' hqyx_pos.ne'
      have ha_lt_top : w x * q x y < ∞ := ENNReal.mul_lt_top hwx_lt_top hqxy_lt_top
      have hb_lt_top : w y * q y x < ∞ := ENNReal.mul_lt_top hwy_lt_top hqyx_lt_top
      -- Proof comment: both off-diagonal directions reduce to the same symmetric `min` normal
      -- form, so detailed balance is just `min_comm`.
      calc
        metropolisMatrix w q x y * w x
          = (w x * q x y) * min 1 (w y * q y x / (w x * q x y)) := by
              rw [metropolisMatrix_apply_offDiag_of_pos (π := w) (q := q) hxy hqxy_pos]
              simp [w, mul_assoc, mul_left_comm, mul_comm]
        _ = min (w x * q x y) (w y * q y x) :=
              mul_min_one_div_eq_min
                (a := w x * q x y) (b := w y * q y x) ha_pos ha_lt_top
        _ = min (w y * q y x) (w x * q x y) := by rw [min_comm]
        _ = (w y * q y x) * min 1 (w x * q x y / (w y * q y x)) :=
              (mul_min_one_div_eq_min
                (a := w y * q y x) (b := w x * q x y) hb_pos hb_lt_top).symm
        _ = metropolisMatrix w q y x * w y := by
              rw [metropolisMatrix_apply_offDiag_of_pos (π := w) (q := q) hyx hqyx_pos]
              simp [w, mul_assoc, mul_left_comm, mul_comm]

section DiscreteState

variable [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- The discrete kernel associated to the Metropolis matrix built from the target distribution `π`
and proposal matrix `q`. The matrix entries use the singleton masses of `π` as the target
weights. -/
@[expose] noncomputable def metropolisKernel (π : ProbabilityMeasure E) (q : E → E → ℝ≥0∞) : Kernel E E :=
  discreteMatrixKernel (metropolisMatrix (fun x : E ↦ (π : Measure E) ({x} : Set E)) q)

-- Proof sketch: unfold `metropolisKernel`; it is defined by applying `discreteMatrixKernel` to
-- the Metropolis matrix whose weights are the singleton masses of `π`.
/-- The Metropolis kernel is the discrete matrix kernel of the Metropolis matrix with weights
given by the singleton masses of the target probability measure `π`. -/
theorem metropolisKernel_def (π : ProbabilityMeasure E) (q : E → E → ℝ≥0∞) :
    metropolisKernel π q =
      discreteMatrixKernel
        (metropolisMatrix (fun x : E ↦ (π : Measure E) ({x} : Set E)) q) := by
  -- This is the defining equation obtained by unfolding `metropolisKernel`.
  rfl

/-- If the proposal matrix is stochastic, then the discrete kernel associated with the Metropolis
matrix is a Markov kernel. -/
theorem metropolisKernel_isMarkovKernel
    (π : ProbabilityMeasure E) (q : E → E → ℝ≥0∞) (hq : IsStochasticMatrix q) :
    IsMarkovKernel (metropolisKernel π q) := by
  simpa [metropolisKernel_def] using
    (discreteMatrixKernel_isMarkovKernel
      (metropolisMatrix (fun x : E ↦ (π : Measure E) ({x} : Set E)) q)
      (metropolisMatrix_isStochasticMatrix
        (fun x : E ↦ (π : Measure E) ({x} : Set E)) q hq))

/-- Evaluating the Metropolis kernel on a singleton gives the corresponding matrix entry. -/
theorem metropolisKernel_apply_singleton
    (π : ProbabilityMeasure E) (q : E → E → ℝ≥0∞)
    (x y : E) :
    metropolisKernel π q x ({y} : Set E) =
      metropolisMatrix (fun z : E ↦ (π : Measure E) ({z} : Set E)) q x y := by
  -- Proof comment: unfold the kernel once and evaluate the discrete matrix row on the singleton.
  rw [metropolisKernel_def, discreteMatrixKernel_singleton]

/-- For a stochastic proposal with symmetric support and strictly positive target singleton
masses, every positive proposal singleton transition stays positive in the Metropolis kernel. -/
theorem metropolisKernel_pos_of_proposalKernel_pos
    (π : ProbabilityMeasure E) (q : E → E → ℝ≥0∞)
    (hq : IsStochasticMatrix q)
    (hπ_pos : ∀ x : E, 0 < (π : Measure E) ({x} : Set E))
    (h_support_symm : ∀ x y : E, 0 < q x y ↔ 0 < q y x)
    {x y : E}
    (hxy : 0 < discreteMatrixKernel q x ({y} : Set E)) :
    0 < metropolisKernel π q x ({y} : Set E) := by
  rw [discreteMatrixKernel_apply_singleton (p := q) (x := y) (y := x)] at hxy
  rw [metropolisKernel_apply_singleton (π := π) (q := q) (x := x) (y := y)]
  by_cases hdiag : x = y
  · subst hdiag
    -- Proof comment: on the diagonal, positive proposal mass forces positive leftover row mass.
    exact metropolisDiagonal_pos_of_proposalDiagonal_pos
      (π := π) (q := q) (hq := hq) x hxy
  · -- Proof comment: off the diagonal, positivity is exactly the support-positivity equivalence
    -- proved above.
    exact (metropolisMatrix_apply_offDiag_pos_iff
      (π := π) (q := q) (hq := hq) (hπ_pos := hπ_pos)
      (h_support_symm := h_support_symm) hdiag).2 hxy

/-- On a countable discrete space, the Metropolis kernel is reversible with respect to its
target when the proposal is stochastic with symmetric support and all target singleton
masses are strictly positive. -/
theorem metropolisKernel_isReversible [Countable E]
    (π : ProbabilityMeasure E) (q : E → E → ℝ≥0∞)
    (hq : IsStochasticMatrix q)
    (hπ_pos : ∀ x : E, 0 < (π : Measure E) ({x} : Set E))
    (h_support_symm : ∀ x y : E, 0 < q x y ↔ 0 < q y x) :
    Kernel.IsReversible (metropolisKernel π q) (π : Measure E) := by
  -- Proof comment: the singleton detailed-balance identity is exactly the entrywise hypothesis of
  -- the countable discrete owner theorem.
  simpa [metropolisKernel_def] using
    (discreteMatrixKernel_isReversible_of_detailedBalance
      (p := metropolisMatrix (fun z : E ↦ (π : Measure E) ({z} : Set E)) q)
      (π := (π : Measure E))
      (hbal := metropolisMatrix_detailedBalance
        (π := π) (q := q) (hq := hq) (hπ_pos := hπ_pos)
        (h_support_symm := h_support_symm)))

end DiscreteState

end ProbabilityTheory
