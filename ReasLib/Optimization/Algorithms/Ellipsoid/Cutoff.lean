/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.Bornology.Constructions
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import ReasLib.InformationTheory.EncodingSize
public import ReasLib.InformationTheory.RationalEncodingBounds
public import ReasLib.Optimization.Algorithms.Ellipsoid

/-!
# Polynomial cutoffs for the ellipsoid method

A cutoff certificate gives a containing initial ellipsoid and an iteration budget
by which the execution returns a correct feasibility output. The main result assumes
volume contraction at each continuation and polynomial encoding bounds for the
initial upper volume bound and the positive lower volume bound for polyhedra with
nonempty interior. Once the containing carrier shrinks below the lower bound, the
polyhedron has empty interior. The resulting cutoff for bounded rational systems
is polynomial in dimension plus encoding size.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.5.
-/

public section

namespace UniformEllipsoidAlgorithm

/-- A cutoff certificate for a rational system packages an initial ellipsoid together with
a cutoff by which the chosen exact ellipsoid run returns the correct tagged output. -/
structure CutoffCertificate
    (algorithm : UniformEllipsoidAlgorithm)
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) where
  /-- The chosen initial ellipsoid for the rational system. -/
  initialEllipsoid : RealEllipsoid n
  /-- The cutoff by which the algorithm returns a correct tagged output. -/
  cutoff : ℕ
  /-- The chosen initial ellipsoid contains the rational polyhedron. -/
  validInitialization : IsValidEllipsoidInitialization A b initialEllipsoid
  /-- Running the exact ellipsoid algorithm from the chosen initialization is correct by the
  stated cutoff. -/
  correctOutput : (algorithm.run A b initialEllipsoid).correctOutputBy cutoff

/-- Build a cutoff certificate from an explicit initial ellipsoid, cutoff, and the two defining
properties. -/
@[expose]
def CutoffCertificate.ofData
    {algorithm : UniformEllipsoidAlgorithm}
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (initialEllipsoid : RealEllipsoid n) (cutoff : ℕ)
    (validInitialization : IsValidEllipsoidInitialization A b initialEllipsoid)
    (correctOutput : (algorithm.run A b initialEllipsoid).correctOutputBy cutoff) :
    CutoffCertificate algorithm A b :=
  { initialEllipsoid := initialEllipsoid
    cutoff := cutoff
    validInitialization := validInitialization
    correctOutput := correctOutput }

namespace CutoffCertificate

/-- Expanding a cutoff certificate gives the initial-ellipsoid validity and correct-output-by
cutoff data that it packages. -/
theorem spec
    {algorithm : UniformEllipsoidAlgorithm}
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (certificate : algorithm.CutoffCertificate A b) :
    IsValidEllipsoidInitialization A b certificate.initialEllipsoid ∧
      (algorithm.run A b certificate.initialEllipsoid).correctOutputBy certificate.cutoff :=
  ⟨certificate.validInitialization, certificate.correctOutput⟩

end CutoffCertificate

/-- `PolynomialCutoffBound π` means that `π` uniformly bounds a cutoff certificate for every
bounded rational polyhedron processed by the fixed exact ellipsoid algorithm. -/
@[expose] def PolynomialCutoffBound
    (algorithm : UniformEllipsoidAlgorithm)
    (π : Polynomial ℕ) : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    Bornology.IsBounded (rational_matrix_polyhedron A b) →
      ∃ certificate : algorithm.CutoffCertificate A b,
        certificate.cutoff ≤ π.eval (n + EncodingSize.rationalLinearSystemEncodingSize A b)

/-- For each bounded rational polyhedron, a polynomial cutoff bound yields a certificate whose
cutoff is at most the polynomial evaluated at the dimension plus the system encoding size. -/
theorem PolynomialCutoffBound.exists_cutoffCertificate
    {algorithm : UniformEllipsoidAlgorithm}
    {π : Polynomial ℕ}
    (hπ : algorithm.PolynomialCutoffBound π)
    (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (h_bounded : Bornology.IsBounded (rational_matrix_polyhedron A b)) :
    ∃ certificate : algorithm.CutoffCertificate A b,
      certificate.cutoff ≤ π.eval (n + EncodingSize.rationalLinearSystemEncodingSize A b) :=
  hπ m n A b h_bounded


open MeasureTheory
open scoped Matrix

/-- The polynomial witness combines the encoding bounds for the lower and upper volume
parameters into one uniform cutoff bound. -/
private noncomputable def cutoffPolynomial (πLower πUpper : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 1 + Polynomial.C 2 * (Polynomial.X + 1) * (πLower + πUpper)

/-- If the system budget `Lsys` is at least the dimension `n`, then the per-step contraction
raised to the iteration budget `2 * (Lsys + 1) * Lsum` is at most `exp (-Lsum)`. -/
private lemma budgetContraction_le_expNeg
    {n Lsys Lsum remaining : ℕ}
    (h_sys_ge_n : n ≤ Lsys)
    (h_remaining : remaining = 2 * (Lsys + 1) * Lsum) :
    (Real.exp (-(1 / (2 * (n : ℝ) + 2)))) ^ remaining ≤
      Real.exp (-(Lsum : ℝ)) := by
  -- The explicit budget makes the repeated shrink factor at most `exp (-Lsum)`.
  have hden_pos : 0 < (2 * (n : ℝ) + 2) := by positivity
  have hmain :
      (remaining : ℝ) * (1 / (2 * (n : ℝ) + 2)) ≥ Lsum := by
    rw [h_remaining]
    have hsuc_le : (n : ℝ) + 1 ≤ (Lsys : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ h_sys_ge_n
    have hLsum_nonneg : 0 ≤ (Lsum : ℝ) := by positivity
    have hratio_ge_one : (1 : ℝ) ≤ ((Lsys : ℝ) + 1) / ((n : ℝ) + 1) := by
      refine (one_le_div (by positivity)).2 hsuc_le
    have hscaled :
        (Lsum : ℝ) ≤ (((Lsys : ℝ) + 1) / ((n : ℝ) + 1)) * Lsum := by
      nlinarith
    have hfactor :
        (((2 * (Lsys + 1) * Lsum : ℕ) : ℝ) * (1 / (2 * (n : ℝ) + 2))) =
          (((Lsys : ℝ) + 1) / ((n : ℝ) + 1)) * Lsum := by
      norm_num [Nat.cast_mul, Nat.cast_add]
      field_simp
    rw [hfactor]
    exact hscaled
  calc
    (Real.exp (-(1 / (2 * (n : ℝ) + 2)))) ^ remaining =
        Real.exp ((remaining : ℝ) * (-(1 / (2 * (n : ℝ) + 2)))) := by
      simpa [mul_comm] using (Real.exp_nat_mul (-(1 / (2 * (n : ℝ) + 2))) remaining).symm
    _ ≤ Real.exp (-(Lsum : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith

/-- If `u ≤ exp (-(Lε + LΔ))`, `0 < δ < exp LΔ`, and `exp (-Lε) < ε`, then `u * δ < ε`. -/
private lemma realShrinkGap_of_expBounds
    {Lε LΔ : ℕ} {u δ ε : ℝ}
    (hu : u ≤ Real.exp (-(Lε + LΔ : ℝ)))
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < Real.exp LΔ)
    (hε_lower : Real.exp (-(Lε : ℝ)) < ε) :
    u * δ < ε := by
  -- Either `u` is already negative, or the exponential upper bound propagates through
  -- multiplication by the positive `δ`.
  by_cases hu_nonneg : 0 ≤ u
  · have hexp_pos : 0 < Real.exp (-(Lε + LΔ : ℝ)) := Real.exp_pos _
    have hmul_le : u * δ ≤ Real.exp (-(Lε + LΔ : ℝ)) * δ := by
      exact mul_le_mul_of_nonneg_right hu hδ_pos.le
    have hmul_lt :
        Real.exp (-(Lε + LΔ : ℝ)) * δ <
          Real.exp (-(Lε + LΔ : ℝ)) * Real.exp LΔ := by
      exact mul_lt_mul_of_pos_left hδ_lt hexp_pos
    calc
      u * δ ≤ Real.exp (-(Lε + LΔ : ℝ)) * δ := hmul_le
      _ < Real.exp (-(Lε + LΔ : ℝ)) * Real.exp LΔ := hmul_lt
      _ = Real.exp (-(Lε : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ < ε := hε_lower
  · have hu_lt : u < 0 := lt_of_not_ge hu_nonneg
    have hmul_lt_zero : u * δ < 0 := mul_neg_of_neg_of_pos hu_lt hδ_pos
    have hε_pos : 0 < ε := lt_trans (Real.exp_pos _) hε_lower
    exact lt_trans hmul_lt_zero hε_pos

/-- The encoding-size bounds on the positive volume parameters `ε` and `Δ` give a strict shrink
inequality at the specified iteration budget. -/
private lemma shrinkGap_of_encodingBounds
    (ρ : ℕ → ENNReal)
    (ε Δ : ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℚ → (Fin m → ℚ) → ℚ)
    (πLower πUpper : Polynomial ℕ)
    (hρ : ∀ n : ℕ,
      ρ n ≤ ENNReal.ofReal (Real.exp (-(1 / (2 * (n : ℝ) + 2)))))
    (hε_pos : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      Bornology.IsBounded (rational_matrix_polyhedron A b) → 0 < ε A b)
    (hΔ_pos : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      Bornology.IsBounded (rational_matrix_polyhedron A b) → 0 < Δ A b)
    (hε_encoding : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      Bornology.IsBounded (rational_matrix_polyhedron A b) →
        EncodingSize.rational (ε A b) ≤
          πLower.eval (n + EncodingSize.rationalLinearSystemEncodingSize A b))
    (hΔ_encoding : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      Bornology.IsBounded (rational_matrix_polyhedron A b) →
        EncodingSize.rational (Δ A b) ≤
          πUpper.eval (n + EncodingSize.rationalLinearSystemEncodingSize A b))
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (h_bounded : Bornology.IsBounded (rational_matrix_polyhedron A b))
    (remaining : ℕ)
    (h_remaining :
      remaining = 2 * (n + EncodingSize.rationalLinearSystemEncodingSize A b + 1) *
        (πLower.eval (n + EncodingSize.rationalLinearSystemEncodingSize A b) +
          πUpper.eval (n + EncodingSize.rationalLinearSystemEncodingSize A b))) :
    (ρ n) ^ remaining * ENNReal.ofReal (Δ A b : ℝ) <
      ENNReal.ofReal (ε A b : ℝ) := by
  let Lsys := n + EncodingSize.rationalLinearSystemEncodingSize A b
  let Lε := πLower.eval Lsys
  let LΔ := πUpper.eval Lsys
  let expBase := Real.exp (-(1 / (2 * (n : ℝ) + 2)))
  have hε_pos' : 0 < ε A b := hε_pos A b h_bounded
  have hΔ_pos' : 0 < Δ A b := hΔ_pos A b h_bounded
  have hε_pos_real : 0 < (ε A b : ℝ) := by
    exact_mod_cast hε_pos'
  have hΔ_pos_real : 0 < (Δ A b : ℝ) := by
    exact_mod_cast hΔ_pos'
  have hε_bounds :
      Real.exp (-(Lε : ℝ)) < (ε A b : ℝ) ∧ (ε A b : ℝ) < Real.exp Lε := by
    -- The lower threshold `ε` inherits exponential upper and lower bounds from its encoding size.
    refine EncodingSize.exp_bounds_of_rational_le hε_pos' ?_
    simpa [Lsys, Lε] using hε_encoding A b h_bounded
  have hΔ_bounds :
      Real.exp (-(LΔ : ℝ)) < (Δ A b : ℝ) ∧ (Δ A b : ℝ) < Real.exp LΔ := by
    -- The initial-volume bound `Δ` obeys the same encoding-controlled exponential barrier.
    refine EncodingSize.exp_bounds_of_rational_le hΔ_pos' ?_
    simpa [Lsys, LΔ] using hΔ_encoding A b h_bounded
  have h_contract_real :
      expBase ^ remaining ≤ Real.exp (-(Lε + LΔ : ℝ)) := by
    -- The explicit budget turns the repeated shrink factor into the target exponential gap.
    have h_sys_ge_n : n ≤ Lsys := by
      simp [Lsys]
    have h_remaining' : remaining = 2 * (Lsys + 1) * (Lε + LΔ) := by
      simpa [Lsys, Lε, LΔ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h_remaining
    simpa [expBase] using
      (budgetContraction_le_expNeg (n := n) (Lsys := Lsys) (Lsum := Lε + LΔ)
        (remaining := remaining) h_sys_ge_n h_remaining')
  have h_shrink_real : expBase ^ remaining * (Δ A b : ℝ) < (ε A b : ℝ) := by
    -- Multiply the contraction bound by the upper bound on `Δ`, then compare with the lower
    -- barrier for `ε`.
    exact realShrinkGap_of_expBounds h_contract_real hΔ_pos_real hΔ_bounds.2 hε_bounds.1
  have hρ_pow :
      (ρ n) ^ remaining ≤ ENNReal.ofReal (expBase ^ remaining) := by
    -- The pointwise shrink bound propagates through the remaining number of iterations.
    calc
      (ρ n) ^ remaining ≤ (ENNReal.ofReal expBase) ^ remaining := by
        exact pow_le_pow_left' (hρ n) remaining
      _ = ENNReal.ofReal (expBase ^ remaining) := by
        rw [← ENNReal.ofReal_pow]
        positivity
  have h_real_to_enn :
      ENNReal.ofReal (expBase ^ remaining * (Δ A b : ℝ)) <
        ENNReal.ofReal (ε A b : ℝ) := by
    -- Convert the real strict inequality into the `ENNReal` comparison used by the volume bound.
    exact (ENNReal.ofReal_lt_ofReal_iff hε_pos_real).2 h_shrink_real
  calc
    (ρ n) ^ remaining * ENNReal.ofReal (Δ A b : ℝ) ≤
        ENNReal.ofReal (expBase ^ remaining) * ENNReal.ofReal (Δ A b : ℝ) := by
      exact mul_le_mul_of_nonneg_right hρ_pow (by positivity)
    _ = ENNReal.ofReal (expBase ^ remaining * (Δ A b : ℝ)) := by
      rw [← ENNReal.ofReal_mul]
      positivity
    _ < ENNReal.ofReal (ε A b : ℝ) := h_real_to_enn

/-- A valid continuation step preserves containment of the rational polyhedron in the
current ellipsoid. -/
private lemma nextStepPreservesInitialization
    (algorithm : UniformEllipsoidAlgorithm)
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {E₀ E E' : RealEllipsoid n} {i : Fin m}
    (h_init : IsValidEllipsoidInitialization A b E)
    (h_step : (algorithm.run A b E₀).step E = .next i E') :
    IsValidEllipsoidInitialization A b E' := by
  -- Read the `.next` branch of `step_valid` as the cut-update certificate for the chosen row.
  have h_valid := (algorithm.run A b E₀).step_valid E h_init
  rw [h_step] at h_valid
  rcases (show
      (b i : ℝ) < ((A.map (Rat.castHom ℝ)) i) ⬝ᵥ E.center ∧
        IsMinimumVolumeCutUpdate A b i E E' by
      simpa [EllipsoidAlgorithmStep.IsValidAt] using h_valid) with
    ⟨_, h_cutUpdate⟩
  have h_cutSubset :
      E.carrier ∩
          {x : Fin n → ℝ | ((A.map (Rat.castHom ℝ)) i) ⬝ᵥ x ≤ (b i : ℝ)} ⊆
        E'.carrier := by
    simpa [IsMinimumVolumeCutUpdate] using h_cutUpdate
  -- Every point in the polyhedron lies in the current carrier and satisfies the chosen cut.
  intro x hx
  have hx_carrier : x ∈ E.carrier := h_init hx
  have hx_system :
      (A.map (Rat.castHom ℝ)) *ᵥ x ≤ fun j ↦ (b j : ℝ) := by
    simpa [mem_rational_matrix_polyhedron] using hx
  have hx_cut : ((A.map (Rat.castHom ℝ)) i) ⬝ᵥ x ≤ (b i : ℝ) := hx_system i
  exact h_cutSubset ⟨hx_carrier, hx_cut⟩

/-- If the remaining contraction budget drives the volume upper bound below the polyhedron’s
lower volume bound, the run with that budget plus one step returns a correct output. -/
private lemma correctOutputFromShrinkBudget
    (algorithm : UniformEllipsoidAlgorithm)
    (ρ : ℕ → ENNReal)
    (ε Δ : ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℚ → (Fin m → ℚ) → ℚ)
    (h_shrink : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      Bornology.IsBounded (rational_matrix_polyhedron A b) →
        ∀ (E₀ E : RealEllipsoid n) (i : Fin m) (E' : RealEllipsoid n),
          (algorithm.run A b E₀).step E = .next i E' →
            volume E'.carrier ≤ ρ n * volume E.carrier)
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (h_bounded : Bornology.IsBounded (rational_matrix_polyhedron A b))
    (h_lower : ENNReal.ofReal (ε A b : ℝ) ≤ volume (rational_matrix_polyhedron A b))
    {E₀ E : RealEllipsoid n} {spent remaining : ℕ}
    (h_init : IsValidEllipsoidInitialization A b E)
    (h_vol : volume E.carrier ≤ (ρ n) ^ spent * ENNReal.ofReal (Δ A b : ℝ))
    (h_gap : (ρ n) ^ (spent + remaining) * ENNReal.ofReal (Δ A b : ℝ) <
      ENNReal.ofReal (ε A b : ℝ)) :
    ((algorithm.run A b E₀).runFor (remaining + 1) E).IsCorrect A b := by
  induction remaining generalizing E spent with
  | zero =>
      -- In the zero-remaining case, the current volume bound already contradicts the lower
      -- threshold for `volume P`, so the branch is impossible.
      have h_poly_vol :
          volume (rational_matrix_polyhedron A b) ≤ volume E.carrier := measure_mono h_init
      have h_current_gap : volume E.carrier < ENNReal.ofReal (ε A b : ℝ) := by
        exact lt_of_le_of_lt h_vol (by simpa using h_gap)
      have h_poly_gap : volume (rational_matrix_polyhedron A b) < ENNReal.ofReal (ε A b : ℝ) :=
        lt_of_le_of_lt h_poly_vol h_current_gap
      exact False.elim ((not_lt_of_ge h_lower) h_poly_gap)
  | succ remaining ih =>
      -- Inspect the operational step and discharge each branch with the corresponding API lemma.
      cases h_step : (algorithm.run A b E₀).step E with
      | feasiblePoint x =>
          have h_valid := (algorithm.run A b E₀).step_valid E h_init
          rw [h_step] at h_valid
          rcases (show x = E.center ∧ x ∈ rational_matrix_polyhedron A b by
              simpa [EllipsoidAlgorithmStep.IsValidAt] using h_valid) with
            ⟨_, hx_mem⟩
          simpa [EllipsoidAlgorithm.runFor, h_step,
            EllipsoidFeasibilityOutput.IsCorrect] using hx_mem
      | emptyInterior =>
          have h_valid := (algorithm.run A b E₀).step_valid E h_init
          rw [h_step] at h_valid
          have h_correct :
              (EllipsoidFeasibilityOutput.emptyInterior :
                EllipsoidFeasibilityOutput n).IsCorrect A b :=
            EllipsoidAlgorithmStep.emptyInterior_isCorrect A b E
              (by simpa [EllipsoidAlgorithmStep.IsValidAt] using h_valid) h_init
          simpa [EllipsoidAlgorithm.runFor, h_step] using h_correct
      | next i E' =>
          have h_init' : IsValidEllipsoidInitialization A b E' :=
            nextStepPreservesInitialization algorithm h_init h_step
          have h_next_vol :
              volume E'.carrier ≤
                (ρ n) ^ (spent + 1) * ENNReal.ofReal (Δ A b : ℝ) := by
            -- One more `.next` step multiplies the current upper volume bound by the shrink factor.
            calc
              volume E'.carrier ≤ ρ n * volume E.carrier := by
                exact h_shrink A b h_bounded E₀ E i E' h_step
              _ ≤ ρ n * ((ρ n) ^ spent * ENNReal.ofReal (Δ A b : ℝ)) := by
                exact mul_le_mul_of_nonneg_left h_vol (by positivity)
              _ = (ρ n) ^ (spent + 1) * ENNReal.ofReal (Δ A b : ℝ) := by
                simp [pow_succ, mul_assoc, mul_comm]
          have h_gap' :
              (ρ n) ^ ((spent + 1) + remaining) * ENNReal.ofReal (Δ A b : ℝ) <
                ENNReal.ofReal (ε A b : ℝ) := by
            simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h_gap
          have h_recursive :=
            ih (spent := spent + 1) (E := E') h_init' h_next_vol h_gap'
          simpa [EllipsoidAlgorithm.runFor, h_step] using h_recursive

/-- The encoding-size bounds on `ε` and `Δ` give a polynomially bounded iteration budget
that shrinks the initial volume upper bound below the positive lower volume threshold. -/
private lemma existsEncodedShrinkBudget
    (ρ : ℕ → ENNReal)
    (ε Δ : ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℚ → (Fin m → ℚ) → ℚ)
    (πLower πUpper : Polynomial ℕ)
    (hρ : ∀ n : ℕ,
      ρ n ≤ ENNReal.ofReal (Real.exp (-(1 / (2 * (n : ℝ) + 2)))))
    (hε_pos : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      Bornology.IsBounded (rational_matrix_polyhedron A b) → 0 < ε A b)
    (hΔ_pos : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      Bornology.IsBounded (rational_matrix_polyhedron A b) → 0 < Δ A b)
    (hε_encoding : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      Bornology.IsBounded (rational_matrix_polyhedron A b) →
        EncodingSize.rational (ε A b) ≤
          πLower.eval (n + EncodingSize.rationalLinearSystemEncodingSize A b))
    (hΔ_encoding : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      Bornology.IsBounded (rational_matrix_polyhedron A b) →
        EncodingSize.rational (Δ A b) ≤
          πUpper.eval (n + EncodingSize.rationalLinearSystemEncodingSize A b))
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (h_bounded : Bornology.IsBounded (rational_matrix_polyhedron A b)) :
    ∃ remaining : ℕ,
      (ρ n) ^ remaining * ENNReal.ofReal (Δ A b : ℝ) <
        ENNReal.ofReal (ε A b : ℝ) ∧
      remaining + 1 ≤ (cutoffPolynomial πLower πUpper).eval
        (n + EncodingSize.rationalLinearSystemEncodingSize A b) := by
  let Lsys := n + EncodingSize.rationalLinearSystemEncodingSize A b
  let remaining :=
    2 * (Lsys + 1) * (πLower.eval Lsys + πUpper.eval Lsys)
  refine ⟨remaining, ?_, ?_⟩
  · -- The explicit budget is exactly the shrink-gap budget proved in the numeric helper.
    refine shrinkGap_of_encodingBounds ρ ε Δ πLower πUpper hρ hε_pos hΔ_pos
      hε_encoding hΔ_encoding A b h_bounded remaining ?_
    simp [remaining, Lsys]
  · -- Evaluating the witness polynomial reproduces `remaining + 1`.
    simp [cutoffPolynomial, remaining, Lsys, Nat.add_comm, Nat.mul_assoc]

/-- For a uniform exact ellipsoid algorithm with the stated dimension-dependent contraction rate
and polynomially encoded positive volume bounds, there is a single polynomial bounding the
cutoff for a correct output on every bounded rational system. The hypotheses supply a
containing initial ellipsoid with volume at most `Δ` and require that each bounded polyhedron
has empty interior or volume at least `ε`. -/
theorem exists_polynomialCutoffBound
    (algorithm : UniformEllipsoidAlgorithm)
    (ρ : ℕ → ENNReal)
    (ε Δ : ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℚ → (Fin m → ℚ) → ℚ)
    (πLower πUpper : Polynomial ℕ)
    (hρ : ∀ n : ℕ,
      ρ n ≤ ENNReal.ofReal (Real.exp (-(1 / (2 * (n : ℝ) + 2)))))
    (h_initial : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      Bornology.IsBounded (rational_matrix_polyhedron A b) →
        ∃ E₀ : RealEllipsoid n,
          IsValidEllipsoidInitialization A b E₀ ∧
            volume E₀.carrier ≤ ENNReal.ofReal (Δ A b : ℝ))
    (h_shrink : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      Bornology.IsBounded (rational_matrix_polyhedron A b) →
        ∀ (E₀ E : RealEllipsoid n) (i : Fin m) (E' : RealEllipsoid n),
          (algorithm.run A b E₀).step E = .next i E' →
            volume E'.carrier ≤ ρ n * volume E.carrier)
    (hε_pos : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      Bornology.IsBounded (rational_matrix_polyhedron A b) → 0 < ε A b)
    (hΔ_pos : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      Bornology.IsBounded (rational_matrix_polyhedron A b) → 0 < Δ A b)
    (h_volumeLower : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      Bornology.IsBounded (rational_matrix_polyhedron A b) →
        interior (rational_matrix_polyhedron A b) = ∅ ∨
          ENNReal.ofReal (ε A b : ℝ) ≤ volume (rational_matrix_polyhedron A b))
    (hε_encoding : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      Bornology.IsBounded (rational_matrix_polyhedron A b) →
        EncodingSize.rational (ε A b) ≤
          πLower.eval (n + EncodingSize.rationalLinearSystemEncodingSize A b))
    (hΔ_encoding : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      Bornology.IsBounded (rational_matrix_polyhedron A b) →
        EncodingSize.rational (Δ A b) ≤
          πUpper.eval (n + EncodingSize.rationalLinearSystemEncodingSize A b)) :
    ∃ π : Polynomial ℕ, algorithm.PolynomialCutoffBound π := by
  refine ⟨cutoffPolynomial πLower πUpper, ?_⟩
  intro m n A b h_bounded
  rcases h_initial A b h_bounded with ⟨E₀, h_init₀, h_vol₀⟩
  rcases h_volumeLower A b h_bounded with h_emptyInterior | h_lower
  · -- If the polyhedron already has empty interior, cutoff `0` is immediately correct.
    refine ⟨CutoffCertificate.ofData E₀ 0 h_init₀ ?_, ?_⟩
    · simp [EllipsoidAlgorithm.correctOutputBy, EllipsoidAlgorithm.runFor,
        EllipsoidFeasibilityOutput.IsCorrect, h_emptyInterior]
    · simp [CutoffCertificate.ofData, cutoffPolynomial]
  · rcases existsEncodedShrinkBudget ρ ε Δ πLower πUpper hρ hε_pos hΔ_pos
        hε_encoding hΔ_encoding A b h_bounded with ⟨remaining, h_gap, h_bound⟩
    refine ⟨CutoffCertificate.ofData E₀ (remaining + 1) h_init₀ ?_, h_bound⟩
    -- Starting from the initial ellipsoid, the shrink-budget lemma gives correctness by the
    -- packaged polynomial cutoff.
    have h_start_vol :
        volume E₀.carrier ≤ (ρ n) ^ 0 * ENNReal.ofReal (Δ A b : ℝ) := by
      simpa using h_vol₀
    have h_gap0 :
        (ρ n) ^ (0 + remaining) * ENNReal.ofReal (Δ A b : ℝ) <
          ENNReal.ofReal (ε A b : ℝ) := by
      simpa using h_gap
    simpa [EllipsoidAlgorithm.correctOutputBy] using
      correctOutputFromShrinkBudget algorithm ρ ε Δ h_shrink A b h_bounded h_lower
        (E₀ := E₀) (E := E₀) (spent := 0) (remaining := remaining)
        h_init₀ h_start_vol h_gap0

end UniformEllipsoidAlgorithm
