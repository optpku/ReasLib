module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ReasLib.Probability.Kernel.Matrix
public import ReasLib.Probability.TransitionMatrix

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
    · rw [metropolisOffDiagonalEntry, if_neg hxy, if_neg hqxy]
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
    · rw [if_neg hy, metropolisMatrix_apply_offDiag π q (Ne.symm hy)]
  calc
    (∑' y : E, metropolisMatrix π q x y) =
        metropolisMatrix π q x x + (∑' y : E, ite (y = x) 0 (metropolisMatrix π q x y)) :=
      ENNReal.tsum_eq_add_tsum_ite x
    _ = (1 - S) + S := by
      rw [metropolisMatrix_apply_diag, hOffDiagSum]
    _ = 1 := tsub_add_cancel_of_le hS_le_one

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

end DiscreteState

end ProbabilityTheory
