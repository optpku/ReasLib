/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.ContinuousInfiniteRelaxation
import ReasLib.Optimization.IntegerProgramming.ContinuousInfiniteRelaxation.Minimality
import ReasLib.Algebra.Order.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Nonnegativity of valid functions for the continuous infinite relaxation on real directions. -/

noncomputable section

public section

open scoped IntegerVectorNotation

variable {q : ℕ}

/-- The ceiling correction coefficient at coordinate `i` is nonnegative,
so it defines a valid `NNReal` mass on the `i`-th standard basis vector. -/
private lemma ceilingBasisCorrectionCoeffNonneg
    (f r : Fin q → ℝ)
    (M : ℕ)
    (i : Fin q) :
    0 ≤ (Int.ceil (f i + (M : ℝ) * r i) : ℝ) - (f i + (M : ℝ) * r i) := by
  -- The ceiling lies above the original coordinate, so the correction is nonnegative.
  exact sub_nonneg.mpr (Int.le_ceil (f i + (M : ℝ) * r i))

/-- The ceiling gap at coordinate `i`, used as the nonnegative mass at the `i`-th standard
basis vector to make `f + (M : ℝ) • r` integral. -/
private def ceilingBasisCorrectionCoeff
    (f r : Fin q → ℝ)
    (M : ℕ)
    (i : Fin q) : NNReal :=
  ⟨(Int.ceil (f i + (M : ℝ) * r i) : ℝ) - (f i + (M : ℝ) * r i),
    ceilingBasisCorrectionCoeffNonneg f r M i⟩

/-- The real value of the ceiling correction coefficient is its defining difference
`⌈f i + M * r i⌉ - (f i + M * r i)`. -/
@[simp] private theorem ceilingBasisCorrectionCoeff_coe
    (f r : Fin q → ℝ)
    (M : ℕ)
    (i : Fin q) :
    ((ceilingBasisCorrectionCoeff f r M i : NNReal) : ℝ) =
      (Int.ceil (f i + (M : ℝ) * r i) : ℝ) - (f i + (M : ℝ) * r i) :=
  rfl

/-- Every ceiling correction coefficient is at most `1`. -/
private lemma ceilingBasisCorrectionCoeff_le_one
    (f r : Fin q → ℝ)
    (M : ℕ)
    (i : Fin q) :
    ((ceilingBasisCorrectionCoeff f r M i : NNReal) : ℝ) ≤ 1 := by
  -- The gap from a real number to its ceiling is always bounded by `1`.
  have hceil_lt :
      (Int.ceil (f i + (M : ℝ) * r i) : ℝ) <
        (f i + (M : ℝ) * r i) + 1 := by
    exact Int.ceil_lt_add_one (f i + (M : ℝ) * r i)
  rw [ceilingBasisCorrectionCoeff_coe]
  linarith

/-- The bounded basis-correction assignment used to make
`f + (M : ℝ) • r` integral. -/
private def ceilingBasisCorrectionAssignment
    (f r : Fin q → ℝ)
    (M : ℕ) : (Fin q → ℝ) →₀ NNReal :=
  Finsupp.single r (M : NNReal) +
    Finset.univ.sum
      (fun i : Fin q ↦
        Finsupp.single (Pi.single i (1 : ℝ)) (ceilingBasisCorrectionCoeff f r M i))

/-- Summing standard-basis singletons and then taking their weighted
vector sum reproduces the expected linear combination of basis vectors. -/
private lemma standardBasisSingletonsVectorSum
    (δ : Fin q → NNReal)
    (s : Finset (Fin q)) :
    (∑ i ∈ s, Finsupp.single (Pi.single i (1 : ℝ)) (δ i)).sum
        (fun r a ↦ (a : ℝ) • r) =
      ∑ i ∈ s, ((δ i : NNReal) : ℝ) • Pi.single i (1 : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      -- The empty family contributes no mass to either side.
      simp
  | @insert i s hi ih =>
      -- Split off one basis singleton and reassemble the tail with the induction hypothesis.
      rw [Finset.sum_insert hi, Finsupp.sum_add_index, ih, Finset.sum_insert hi]
      · simp
      · intro r
        simp
      · intro r a b
        simp [NNReal.coe_add, add_smul]

/-- Summing standard-basis singletons and then evaluating the cut defined
by `ψ` reproduces the expected finite weighted basis sum. -/
private lemma standardBasisSingletonsCutSum
    (ψ : (Fin q → ℝ) → ℝ)
    (δ : Fin q → NNReal)
    (s : Finset (Fin q)) :
    (∑ i ∈ s, Finsupp.single (Pi.single i (1 : ℝ)) (δ i)).sum
        (fun r a ↦ ψ r * (a : ℝ)) =
      ∑ i ∈ s, ψ (Pi.single i (1 : ℝ)) * ((δ i : NNReal) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      -- The empty family contributes no cut value.
      simp
  | @insert i s hi ih =>
      -- Split off one basis singleton and reassemble the tail with the induction hypothesis.
      rw [Finset.sum_insert hi, Finsupp.sum_add_index, ih, Finset.sum_insert hi]
      · simp
      · intro r
        simp
      · intro r a b
        simp [NNReal.coe_add, left_distrib]

/-- The basis-correction assignment has vector sum
`(M : ℝ) • r + ∑ i, δ_i e_i`, where `δ_i` is the ceiling correction at coordinate `i`. -/
private lemma ceilingBasisCorrectionAssignmentVectorSum
    (f r : Fin q → ℝ)
    (M : ℕ) :
    (ceilingBasisCorrectionAssignment f r M).sum (fun s a ↦ (a : ℝ) • s) =
      (M : ℝ) • r +
        (fun i ↦ ((ceilingBasisCorrectionCoeff f r M i : NNReal) : ℝ)) := by
  have hsingle :
      (Finsupp.single r (M : NNReal)).sum (fun s a ↦ (a : ℝ) • s) =
        (M : ℝ) • r := by
    -- The singleton at `r` contributes exactly `(M : ℝ) • r`.
    simp
  have hbasis :
      (Finset.univ.sum
          (fun i : Fin q ↦
            Finsupp.single (Pi.single i (1 : ℝ))
              (ceilingBasisCorrectionCoeff f r M i))).sum
          (fun s a ↦ (a : ℝ) • s) =
        ∑ i : Fin q,
          ((ceilingBasisCorrectionCoeff f r M i : NNReal) : ℝ) •
            Pi.single i (1 : ℝ) := by
    -- The basis part linearizes to the expected weighted basis-vector combination.
    simpa using
      standardBasisSingletonsVectorSum
        (δ := ceilingBasisCorrectionCoeff f r M) (s := Finset.univ)
  have hbasis' :
      (∑ i : Fin q,
          ((ceilingBasisCorrectionCoeff f r M i : NNReal) : ℝ) •
            Pi.single i (1 : ℝ)) =
        (fun i ↦ ((ceilingBasisCorrectionCoeff f r M i : NNReal) : ℝ)) := by
    -- Summing the weighted standard basis vectors reconstructs the correction vector.
    funext j
    simp [Pi.smul_apply, Pi.single_apply]
  rw [ceilingBasisCorrectionAssignment, Finsupp.sum_add_index]
  · rw [hsingle, hbasis, hbasis']
  · intro s
    simp
  · intro s a b
    simp [NNReal.coe_add, add_smul]

/-- The ceiling-corrected assignment is feasible for the continuous
infinite relaxation `R_f`. -/
private lemma ceilingBasisCorrectionFeasible
    {f : Fin q → ℝ}
    (r : Fin q → ℝ)
    (M : ℕ) :
    ceilingBasisCorrectionAssignment f r M ∈ continuous_infinite_relaxation_feasible_set f := by
  rw [mem_continuous_infinite_relaxation_feasible_set_iff]
  refine (mem_integerVectors_iff).2 ?_
  refine ⟨fun i ↦ Int.ceil (f i + (M : ℝ) * r i), ?_⟩
  -- Normalize the balance vector through the explicit basis-correction decomposition.
  ext i
  rw [continuous_infinite_balance, ceilingBasisCorrectionAssignmentVectorSum, Pi.add_apply,
    Pi.add_apply, Pi.smul_apply]
  rw [ceilingBasisCorrectionCoeff_coe]
  have hcoord :
      (Int.ceil (f i + (M : ℝ) * r i) : ℝ) =
        f i + ((M : ℝ) * r i +
          ((Int.ceil (f i + (M : ℝ) * r i) : ℝ) - (f i + (M : ℝ) * r i))) := by
    ring
  simpa [Function.comp_def, smul_eq_mul] using hcoord.symm

/-- The cut value of the ceiling-corrected assignment is the affine term
`ψ r * M` plus the finite basis-correction contribution. -/
private lemma ceilingBasisCorrectionCutSum
    {f : Fin q → ℝ}
    (ψ : (Fin q → ℝ) → ℝ)
    (r : Fin q → ℝ)
    (M : ℕ) :
    (ceilingBasisCorrectionAssignment f r M).sum (fun s a ↦ ψ s * (a : ℝ)) =
      ψ r * (M : ℝ) +
        ∑ i : Fin q,
          ψ (Pi.single i (1 : ℝ)) *
            ((ceilingBasisCorrectionCoeff f r M i : NNReal) : ℝ) := by
  have hsingle :
      (Finsupp.single r (M : NNReal)).sum (fun s a ↦ ψ s * (a : ℝ)) =
        ψ r * (M : ℝ) := by
    -- The singleton at `r` contributes exactly the slope term `ψ r * M`.
    simp
  have hbasis :
      (Finset.univ.sum
          (fun i : Fin q ↦
            Finsupp.single (Pi.single i (1 : ℝ))
              (ceilingBasisCorrectionCoeff f r M i))).sum
          (fun s a ↦ ψ s * (a : ℝ)) =
        ∑ i : Fin q,
          ψ (Pi.single i (1 : ℝ)) *
            ((ceilingBasisCorrectionCoeff f r M i : NNReal) : ℝ) := by
    -- The basis part linearizes to the expected finite correction sum.
    simpa using
      standardBasisSingletonsCutSum
        (ψ := ψ) (δ := ceilingBasisCorrectionCoeff f r M) (s := Finset.univ)
  rw [ceilingBasisCorrectionAssignment, Finsupp.sum_add_index]
  · rw [hsingle, hbasis]
  · intro s
    simp
  · intro s a b
    simp [NNReal.coe_add, left_distrib]

/-- A continuous-valid function is nonnegative on each standard basis
vector. -/
private lemma continuousValidFunctionNonnegOnStandardBasis
    {f : Fin q → ℝ}
    {ψ : (Fin q → ℝ) → ℝ}
    (hψ : IsValidFunctionForContinuousInfiniteRelaxation f ψ)
    (i : Fin q) :
    0 ≤ ψ (Pi.single i (1 : ℝ)) := by
  let e : Fin q → ℚ := fun j ↦ if j = i then (1 : ℚ) else 0
  have hrational :
      0 ≤ ψ (fun j ↦ (e j : ℝ)) :=
    continuousInfiniteValidFunctionNonnegOnRationalVectors
      (f := f) (ψ := ψ) hψ e
  have he :
      (fun j ↦ (e j : ℝ)) = Pi.single i (1 : ℝ) := by
    -- The chosen rational vector is exactly the `i`-th standard basis vector after casting.
    funext j
    by_cases hji : j = i
    · subst hji
      simp [e]
    · simp [e, hji]
  simpa [he] using hrational

/-- Every valid function for the continuous infinite relaxation is
pointwise nonnegative. -/
lemma continuousValidFunctionNonnegative
    {f : Fin q → ℝ}
    {ψ : (Fin q → ℝ) → ℝ}
    (hψ : IsValidFunctionForContinuousInfiniteRelaxation f ψ)
    (r : Fin q → ℝ) :
    0 ≤ ψ r := by
  by_contra hnonneg
  have hneg : ψ r < 0 := lt_of_not_ge hnonneg
  let C : ℝ := ∑ i : Fin q, ψ (Pi.single i (1 : ℝ))
  obtain ⟨M, hM⟩ :=
    exists_nat_cutViolation_of_negativeSlope
      (a := C) (b := ψ r) (D := 1) hneg (by norm_num)
  have hfeasible :
      ceilingBasisCorrectionAssignment f r M ∈
        continuous_infinite_relaxation_feasible_set f :=
    ceilingBasisCorrectionFeasible (f := f) (r := r) M
  have hvalid :
      1 ≤
        (ceilingBasisCorrectionAssignment f r M).sum
          (fun s a ↦ ψ s * (a : ℝ)) :=
    continuous_infinite_valid_function_one_le hψ hfeasible
  rw [ceilingBasisCorrectionCutSum (f := f) (ψ := ψ) (r := r) (M := M)] at hvalid
  have hcorr_le :
      (∑ i : Fin q,
          ψ (Pi.single i (1 : ℝ)) *
            ((ceilingBasisCorrectionCoeff f r M i : NNReal) : ℝ)) ≤ C := by
    -- Each correction coefficient lies in `[0, 1]`, so the total correction is bounded by the
    -- fixed sum of basis values of `ψ`.
    dsimp [C]
    refine Finset.sum_le_sum ?_
    intro i hi
    have hψi_nonneg : 0 ≤ ψ (Pi.single i (1 : ℝ)) :=
      continuousValidFunctionNonnegOnStandardBasis hψ i
    calc
      ψ (Pi.single i (1 : ℝ)) *
          ((ceilingBasisCorrectionCoeff f r M i : NNReal) : ℝ) ≤
        ψ (Pi.single i (1 : ℝ)) * 1 := by
          exact mul_le_mul_of_nonneg_left
            (ceilingBasisCorrectionCoeff_le_one f r M i) hψi_nonneg
      _ = ψ (Pi.single i (1 : ℝ)) := by ring
  have hvalid' : 1 ≤ ψ r * (M : ℝ) + C := by
    linarith
  have hcut_lt : C + ψ r * (M : ℝ) < 1 := by
    -- Choose `M` so that the negative slope at `r` eventually forces the affine expression below
    -- `1`.
    simpa [C, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using hM
  linarith
