/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Martingale.Centering
public import ReasLib.Probability.Martingale.Basic
import Mathlib.Tactic.Ring
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Predictable square variation in discrete time

The canonical square variation is the predictable part of the squared process.
It starts at zero and is unique up to almost-sure equality at each time among
predictable processes whose subtraction from the square gives a martingale.

For a square-integrable martingale it equals the sum of the conditional second
moments of the increments and is almost surely nonnegative and increasing. On a
probability space its expectation at time `n` is both the increase in the second
moment and the variance of the increment from time zero. With bounded increments,
centering at time zero preserves the square variation.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 10.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]

/-- The square variation of a real discrete-time process is the predictable part of its
pointwise square with respect to the filtration `ℱ` and measure `μ`. -/
noncomputable abbrev squareVariation (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ)
    (μ : Measure Ω) : ℕ → Ω → ℝ :=
  predictablePart (fun n ω ↦ X n ω ^ 2) ℱ μ

scoped notation "⟨" X "⟩[" ℱ ", " μ "]" =>
  predictablePart (fun n ω ↦ X n ω ^ 2) ℱ μ

variable {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {X A : ℕ → Ω → ℝ}

/-- The canonical square variation starts at `0`. -/
@[simp] theorem squareVariation_zero : squareVariation X ℱ μ 0 = 0 :=
  predictablePart_zero

/-- The canonical square variation is predictable. -/
theorem squareVariation_predictable : IsStronglyPredictable ℱ (squareVariation X ℱ μ) :=
  isPredictable_predictablePart

/-- A process `A` is a square-variation witness for `X` if it starts at `0`, is
predictable, and the compensated square process `X² - A` is a martingale. The canonical
square variation is the predictable part of `X²`. -/
@[expose] def IsSquareVariationProcess (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (X A : ℕ → Ω → ℝ) : Prop :=
  A 0 = 0 ∧
    IsStronglyPredictable ℱ A ∧
    Martingale (fun n ω ↦ X n ω ^ 2 - A n ω) ℱ μ

namespace IsSquareVariationProcess

/-- A square-variation process starts at `0`. -/
theorem zero (hA : IsSquareVariationProcess ℱ μ X A) : A 0 = 0 := by
  rcases hA with ⟨h0, -, -⟩
  exact h0

/-- A square-variation process is predictable. -/
theorem predictable (hA : IsSquareVariationProcess ℱ μ X A) : IsStronglyPredictable ℱ A := by
  rcases hA with ⟨-, hpred, -⟩
  exact hpred

/-- For a square-variation process, the compensated square process is a martingale. -/
theorem martingale_sq_sub (hA : IsSquareVariationProcess ℱ μ X A) :
    Martingale (fun n ω ↦ X n ω ^ 2 - A n ω) ℱ μ := by
  rcases hA with ⟨-, -, hm⟩
  exact hm

/-- If every squared slice of `X` is integrable and the filtration is sigma-finite for `μ`,
any square-variation witness `A` agrees almost everywhere at each fixed time with the
canonical square variation of `X`. -/
theorem predictablePart_sq_ae_eq [SigmaFiniteFiltration μ ℱ]
    (hA : IsSquareVariationProcess ℱ μ X A)
    (hXsq : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ) :
    ∀ n, squareVariation X ℱ μ n =ᵐ[μ] A n := by
  let M : ℕ → Ω → ℝ := fun n ω ↦ X n ω ^ 2 - A n ω
  have hM : Martingale M ℱ μ := hA.martingale_sq_sub
  have hA_stronglyAdapted : StronglyAdapted ℱ fun n ↦ A (n + 1) :=
    hA.predictable.measurable_add_one
  have hA_int : ∀ n, Integrable (A n) μ := by
    intro n
    have hA_eq : A n = fun ω ↦ X n ω ^ 2 - M n ω := by
      ext ω
      exact (sub_sub_cancel (X n ω ^ 2) (A n ω)).symm
    rw [hA_eq]
    exact (hXsq n).sub (hM.integrable n)
  -- The Doob decomposition identifies A as the predictable part of the sum M + A.
  have hMA : M + A = fun n ω ↦ X n ω ^ 2 := by
    ext n ω
    exact sub_add_cancel (X n ω ^ 2) (A n ω)
  intro n
  simpa only [hMA, squareVariation] using
    predictablePart_add_ae_eq hM hA_stronglyAdapted hA.zero hA_int n

end IsSquareVariationProcess

section

variable {Ω : Type u} {m0 : MeasurableSpace Ω}
variable {μ : Measure Ω} {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}

/-- For a real discrete-time martingale on a filtration that is sigma-finite for `μ`, if every
squared slice is integrable, subtracting the canonical square variation from the squared process
yields a martingale. The compensated process is the martingale part of the squared process in
the Doob decomposition. -/
theorem square_sub_squareVariation_martingale [SigmaFiniteFiltration μ ℱ]
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ) :
    Martingale (fun n ω ↦ X n ω ^ 2 - squareVariation (mΩ := m0) X ℱ μ n ω) ℱ μ := by
  have hSquare : StronglyAdapted ℱ (fun n ω ↦ X n ω ^ 2) := by
    have hMul : X * X = fun n ω ↦ X n ω ^ 2 := by
      funext n ω
      simp only [Pi.mul_apply, pow_two]
    rw [← hMul]
    exact hX.stronglyAdapted.mul hX.stronglyAdapted
  have hPart : martingalePart (fun n ω ↦ X n ω ^ 2) ℱ μ =
      fun n ω ↦ X n ω ^ 2 - squareVariation (mΩ := m0) X ℱ μ n ω := by
    funext n ω
    simp only [martingalePart, squareVariation, Pi.sub_apply]
  rw [← hPart]
  exact martingale_martingalePart hSquare hXsq

end

end ProbabilityTheory

section

open ProbabilityTheory
open scoped ProbabilityTheory

variable {Ω : Type u} {m0 : MeasurableSpace Ω}
variable {μ : Measure Ω} {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}

/-- For a square-integrable discrete-time martingale, the conditional expectation of the difference
of successive squares equals the conditional second moment of the increment almost everywhere. -/
theorem condExp_sqMomentDiff_eq_condExp_sqIncrement
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ) (i : ℕ) :
    μ[(fun ω ↦ X (i + 1) ω ^ 2 - X i ω ^ 2) | ℱ i] =ᵐ[μ]
      μ[(fun ω ↦ (X (i + 1) ω - X i ω) ^ 2) | ℱ i] := by
  let inc : Ω → ℝ := fun ω ↦ X (i + 1) ω - X i ω
  let cross : Ω → ℝ := fun ω ↦ inc ω * X i ω
  have hXiMeas : StronglyMeasurable[ℱ i] (X i) := hX.stronglyMeasurable i
  have hXiLp : MemLp (X i) 2 μ :=
    (memLp_two_iff_integrable_sq ((hXiMeas.mono (ℱ.le i)).aestronglyMeasurable)).2 (hXsq i)
  have hXiSuccLp : MemLp (X (i + 1)) 2 μ :=
    (memLp_two_iff_integrable_sq
      (((hX.stronglyMeasurable (i + 1)).mono (ℱ.le (i + 1))).aestronglyMeasurable)).2
      (hXsq (i + 1))
  have hIncLp : MemLp inc 2 μ := hXiSuccLp.sub hXiLp
  have hIncInt : Integrable inc μ := (hX.integrable (i + 1)).sub (hX.integrable i)
  have hCrossInt : Integrable cross μ := hIncLp.integrable_mul hXiLp
  have hIncZero : μ[inc | ℱ i] =ᵐ[μ] 0 := by
    have hXiCond : μ[X i | ℱ i] =ᵐ[μ] X i := hX.condExp_ae_eq (le_rfl : i ≤ i)
    -- Rewrite the conditional expectation of the increment via the martingale relation.
    refine (condExp_sub (hX.integrable (i + 1)) (hX.integrable i) (ℱ i)).trans ?_
    refine ((hX.condExp_ae_eq (Nat.le_succ i)).sub hXiCond).trans ?_
    simp
  have hScaledCrossZero : (2 : ℝ) • (μ[inc | ℱ i] * X i) =ᵐ[μ] 0 := by
    filter_upwards [hIncZero] with ω hω
    simp [hω]
  -- Split the difference of squares into the squared increment and the martingale cross term.
  calc
    μ[(fun ω ↦ X (i + 1) ω ^ 2 - X i ω ^ 2) | ℱ i] =ᵐ[μ]
        μ[fun ω ↦ inc ω ^ 2 + (2 : ℝ) • cross ω | ℱ i] := by
      refine condExp_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp [inc, cross]
      ring
    _ =ᵐ[μ] μ[fun ω ↦ inc ω ^ 2 | ℱ i] + μ[(2 : ℝ) • cross | ℱ i] := by
      exact condExp_add hIncLp.integrable_sq (hCrossInt.const_mul 2) (ℱ i)
    _ =ᵐ[μ] μ[fun ω ↦ inc ω ^ 2 | ℱ i] + (2 : ℝ) • μ[cross | ℱ i] := by
      exact (Filter.EventuallyEq.rfl.add (condExp_smul (μ := μ) (m := ℱ i) (2 : ℝ) cross))
    _ =ᵐ[μ] μ[fun ω ↦ inc ω ^ 2 | ℱ i] + (2 : ℝ) • (μ[inc | ℱ i] * X i) := by
      exact Filter.EventuallyEq.rfl.add
        ((condExp_mul_of_stronglyMeasurable_right hXiMeas hCrossInt hIncInt).const_smul 2)
    _ =ᵐ[μ] μ[fun ω ↦ inc ω ^ 2 | ℱ i] + 0 := by
      exact Filter.EventuallyEq.rfl.add hScaledCrossZero
    _ =ᵐ[μ] μ[(fun ω ↦ (X (i + 1) ω - X i ω) ^ 2) | ℱ i] := by
      simp [inc]

namespace MeasureTheory.Martingale

/-- For a real discrete-time martingale on a filtration that is sigma-finite for `μ`, if every
squared slice is integrable, the canonical square variation starts at zero, is strongly predictable,
and compensates the squared process to give a martingale. -/
theorem isSquareVariationProcess [SigmaFiniteFiltration μ ℱ]
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ) :
    IsSquareVariationProcess (mΩ := m0) ℱ μ X (squareVariation (mΩ := m0) X ℱ μ) :=
  ⟨squareVariation_zero, squareVariation_predictable,
    ProbabilityTheory.square_sub_squareVariation_martingale hX hXsq⟩

/-- For a square-integrable discrete-time martingale on a probability space, the second moment of
one increment equals the difference of the successive second moments. -/
theorem integral_sq_increment_eq_sub_secondMoment [IsProbabilityMeasure μ]
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ) (i : ℕ) :
    μ[(fun ω ↦ (X (i + 1) ω - X i ω) ^ 2)] =
      μ[(fun ω ↦ X (i + 1) ω ^ 2)] - μ[(fun ω ↦ X i ω ^ 2)] := by
  -- Integrate the conditional-expectation identity and collapse both conditional expectations.
  calc
    μ[(fun ω ↦ (X (i + 1) ω - X i ω) ^ 2)] =
        μ[μ[(fun ω ↦ (X (i + 1) ω - X i ω) ^ 2) | ℱ i]] := by
      symm
      exact integral_condExp (ℱ.le i)
    _ = μ[μ[(fun ω ↦ X (i + 1) ω ^ 2 - X i ω ^ 2) | ℱ i]] := by
      exact integral_congr_ae (condExp_sqMomentDiff_eq_condExp_sqIncrement hX hXsq i).symm
    _ = μ[(fun ω ↦ X (i + 1) ω ^ 2 - X i ω ^ 2)] := by
      exact integral_condExp (ℱ.le i)
    _ = μ[(fun ω ↦ X (i + 1) ω ^ 2)] - μ[(fun ω ↦ X i ω ^ 2)] := by
      simpa using integral_sub' (hXsq (i + 1)) (hXsq i)

/-- For a square-integrable discrete-time martingale on a probability space, the sum of the second
moments of its first `n` increments telescopes to the second moment at time `n` minus that at zero. -/
theorem sum_integral_sq_increment_eq_sub_secondMoment [IsProbabilityMeasure μ]
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ) :
    ∀ n, (∑ i ∈ Finset.range n, μ[(fun ω ↦ (X (i + 1) ω - X i ω) ^ 2)]) =
      μ[(fun ω ↦ X n ω ^ 2)] - μ[(fun ω ↦ X 0 ω ^ 2)]
  | 0 => by
      simp
  | n + 1 => by
      -- Add the last increment and use the one-step identity to telescope the scalar sum.
      rw [Finset.sum_range_succ, sum_integral_sq_increment_eq_sub_secondMoment hX hXsq n,
        integral_sq_increment_eq_sub_secondMoment hX hXsq n]
      ring

/-- For a square-integrable discrete-time martingale on a probability space, the cross moment of
`X n` and `X 0` equals the second moment of `X 0`. -/
theorem integral_mul_initial_eq_integral_sq [IsProbabilityMeasure μ]
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ) (n : ℕ) :
    μ[(fun ω ↦ X n ω * X 0 ω)] = μ[(fun ω ↦ X 0 ω ^ 2)] := by
  have hXnLp : MemLp (X n) 2 μ :=
    (memLp_two_iff_integrable_sq
      (((hX.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable)).2 (hXsq n)
  have hX0Lp : MemLp (X 0) 2 μ :=
    (memLp_two_iff_integrable_sq
      (((hX.stronglyMeasurable 0).mono (ℱ.le 0)).aestronglyMeasurable)).2 (hXsq 0)
  have hProdInt : Integrable (fun ω ↦ X n ω * X 0 ω) μ :=
    hXnLp.integrable_mul hX0Lp
  have hCond :
      μ[(fun ω ↦ X n ω * X 0 ω) | ℱ 0] =ᵐ[μ] (fun ω ↦ X 0 ω ^ 2) := by
    -- Pull the initial value outside the conditional expectation and then use `E[X_n | ℱ_0] = X_0`.
    refine (condExp_mul_of_stronglyMeasurable_right (hX.stronglyMeasurable 0) hProdInt
      (hX.integrable n)).trans ?_
    refine ((hX.condExp_ae_eq (Nat.zero_le n)).mul Filter.EventuallyEq.rfl).trans ?_
    filter_upwards with ω
    change X 0 ω * X 0 ω = X 0 ω ^ 2
    ring
  -- Integrate the conditional identity to obtain the scalar cross-term formula.
  calc
    μ[(fun ω ↦ X n ω * X 0 ω)] = μ[μ[(fun ω ↦ X n ω * X 0 ω) | ℱ 0]] := by
      symm
      exact integral_condExp (ℱ.le 0)
    _ = μ[(fun ω ↦ X 0 ω ^ 2)] := by
      exact integral_congr_ae hCond

/-- For a square-integrable discrete-time martingale on a probability space, the variance of
`X n - X 0` equals the second moment at time `n` minus that at zero. -/
theorem variance_increment_eq_sub_secondMoment [IsProbabilityMeasure μ]
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ) (n : ℕ) :
    Var[fun ω ↦ X n ω - X 0 ω; μ] = μ[(fun ω ↦ X n ω ^ 2)] - μ[(fun ω ↦ X 0 ω ^ 2)] := by
  have hXnLp : MemLp (X n) 2 μ :=
    (memLp_two_iff_integrable_sq
      (((hX.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable)).2 (hXsq n)
  have hX0Lp : MemLp (X 0) 2 μ :=
    (memLp_two_iff_integrable_sq
      (((hX.stronglyMeasurable 0).mono (ℱ.le 0)).aestronglyMeasurable)).2 (hXsq 0)
  have hIncLp : MemLp (fun ω ↦ X n ω - X 0 ω) 2 μ := hXnLp.sub hX0Lp
  have hCrossInt : Integrable (fun ω ↦ X n ω * X 0 ω) μ :=
    hXnLp.integrable_mul hX0Lp
  have hMeanEq : μ[X 0] = μ[X n] := by
    simpa using hX.setIntegral_eq (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
  have hMeanZero : μ[(fun ω ↦ X n ω - X 0 ω)] = 0 := by
    -- The martingale increment has zero expectation because martingale expectations are constant.
    change ∫ ω, (X n ω - X 0 ω) ∂μ = 0
    calc
      ∫ ω, (X n ω - X 0 ω) ∂μ = μ[X n] - μ[X 0] := by
        simpa using integral_sub' (hX.integrable n) (hX.integrable 0)
      _ = 0 := by rw [← hMeanEq, sub_self]
  have hMidInt : Integrable (fun ω ↦ X n ω ^ 2 - 2 * (X n ω * X 0 ω)) μ := by
    exact (hXsq n).sub (hCrossInt.const_mul 2)
  have hSecondMoment :
      ∫ ω, (X n ω - X 0 ω) ^ 2 ∂μ =
        ∫ ω, X n ω ^ 2 ∂μ - 2 * ∫ ω, X n ω * X 0 ω ∂μ + ∫ ω, X 0 ω ^ 2 ∂μ := by
    have hDecomp :
        (fun ω ↦ (X n ω - X 0 ω) ^ 2) =
          fun ω ↦ (X n ω ^ 2 - 2 * (X n ω * X 0 ω)) + X 0 ω ^ 2 := by
      ext ω
      ring
    have hMid :
        ∫ ω, (X n ω ^ 2 - 2 * (X n ω * X 0 ω)) ∂μ =
          ∫ ω, X n ω ^ 2 ∂μ - 2 * ∫ ω, X n ω * X 0 ω ∂μ := by
      calc
        ∫ ω, (X n ω ^ 2 - 2 * (X n ω * X 0 ω)) ∂μ =
            ∫ ω, X n ω ^ 2 ∂μ - ∫ ω, 2 * (X n ω * X 0 ω) ∂μ := by
          simpa using integral_sub' (hXsq n) (hCrossInt.const_mul 2)
        _ = ∫ ω, X n ω ^ 2 ∂μ - 2 * ∫ ω, X n ω * X 0 ω ∂μ := by
          rw [integral_const_mul]
    rw [hDecomp, integral_add hMidInt (hXsq 0), hMid]
  -- Expand the variance into a second moment and simplify the resulting cross term.
  rw [variance_eq_sub hIncLp]
  suffices hVariance :
      ∫ ω, (X n ω - X 0 ω) ^ 2 ∂μ = μ[(fun ω ↦ X n ω ^ 2)] - μ[(fun ω ↦ X 0 ω ^ 2)] by
    simpa [hMeanZero, Pi.pow_apply] using hVariance
  calc
    ∫ ω, (X n ω - X 0 ω) ^ 2 ∂μ =
        ∫ ω, X n ω ^ 2 ∂μ - 2 * ∫ ω, X n ω * X 0 ω ∂μ + ∫ ω, X 0 ω ^ 2 ∂μ := hSecondMoment
    _ = μ[(fun ω ↦ X n ω ^ 2)] - μ[(fun ω ↦ X 0 ω ^ 2)] := by
      rw [integral_mul_initial_eq_integral_sq hX hXsq n]
      ring_nf

end MeasureTheory.Martingale

/-- At each fixed time `n`, the square variation of a square-integrable discrete-time martingale,
defined as the predictable part of its square, equals almost everywhere the sum of the conditional
second moments of its increments up to time `n`. -/
theorem squareVariation_eq_sum_condExp_sq_increment
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ) (n : ℕ) :
    squareVariation X ℱ μ n =ᵐ[μ]
      fun ω ↦ ∑ i ∈ Finset.range n, μ[(fun ω ↦ (X (i + 1) ω - X i ω) ^ 2) | ℱ i] ω := by
  -- Expand the predictable part into the sum of one-step conditional expectations.
  have hsum :
      (∑ i ∈ Finset.range n, μ[(fun ω ↦ X (i + 1) ω ^ 2) - (fun ω ↦ X i ω ^ 2) | ℱ i]) =ᵐ[μ]
        ∑ i ∈ Finset.range n, μ[(fun ω ↦ (X (i + 1) ω - X i ω) ^ 2) | ℱ i] :=
    eventuallyEq_sum (s := Finset.range n) fun i _ ↦
      condExp_sqMomentDiff_eq_condExp_sqIncrement hX hXsq i
  filter_upwards [hsum] with ω hω
  simpa [predictablePart] using hω

namespace ProbabilityTheory

/-- Every deterministic slice of the square variation of a square-integrable martingale is
integrable. -/
theorem integrable_squareVariation
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ) (n : ℕ) :
    Integrable (squareVariation X ℱ μ n) μ := by
  have hSum : Integrable (fun ω ↦ ∑ i ∈ Finset.range n,
      μ[(fun ω ↦ (X (i + 1) ω - X i ω) ^ 2) | ℱ i] ω) μ :=
    integrable_finsetSum (Finset.range n) fun i _ ↦ integrable_condExp
  exact hSum.congr (squareVariation_eq_sum_condExp_sq_increment hX hXsq n).symm

/-- The square variation of a square-integrable martingale is increasing in time on a common
event of full measure. -/
theorem squareVariation_ae_monotone
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ) :
    ∀ᵐ ω ∂μ, Monotone (fun n ↦ squareVariation X ℱ μ n ω) := by
  have hSum : ∀ᵐ ω ∂μ, ∀ n : ℕ, squareVariation X ℱ μ n ω =
      ∑ i ∈ Finset.range n, μ[(fun ω ↦ (X (i + 1) ω - X i ω) ^ 2) | ℱ i] ω :=
    ae_all_iff.2 fun n ↦ squareVariation_eq_sum_condExp_sq_increment hX hXsq n
  have hNonneg : ∀ᵐ ω ∂μ, ∀ i : ℕ,
      0 ≤ μ[(fun ω ↦ (X (i + 1) ω - X i ω) ^ 2) | ℱ i] ω :=
    ae_all_iff.2 fun i ↦ condExp_nonneg (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)
  filter_upwards [hSum, hNonneg] with ω hSumω hNonnegω
  intro n m hnm
  change squareVariation X ℱ μ n ω ≤ squareVariation X ℱ μ m ω
  rw [hSumω n, hSumω m]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hnm)
    (fun i _ _ ↦ hNonnegω i)

/-- The square variation of a square-integrable martingale is nonnegative at every time on a
common event of full measure. -/
theorem squareVariation_nonneg_ae
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ) :
    ∀ᵐ ω ∂μ, ∀ n, 0 ≤ squareVariation X ℱ μ n ω := by
  filter_upwards [squareVariation_ae_monotone hX hXsq] with ω hω
  intro n
  simpa only [squareVariation_zero, Pi.zero_apply] using hω (Nat.zero_le n)

/-- For a square-integrable discrete-time martingale on a probability space, the expectation of the
square variation at time `n` equals the variance of `X n - X 0`. -/
theorem integral_squareVariation_eq_variance [IsProbabilityMeasure μ]
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ) (n : ℕ) :
    μ[squareVariation X ℱ μ n] = Var[fun ω ↦ X n ω - X 0 ω; μ] := by
  -- Normalize the square variation to a telescoping sum of second moments.
  calc
    μ[squareVariation X ℱ μ n] =
        μ[fun ω ↦ ∑ i ∈ Finset.range n, μ[(fun ω ↦ (X (i + 1) ω - X i ω) ^ 2) | ℱ i] ω] := by
      exact integral_congr_ae (squareVariation_eq_sum_condExp_sq_increment hX hXsq n)
    _ = ∑ i ∈ Finset.range n, μ[(fun ω ↦ (X (i + 1) ω - X i ω) ^ 2)] := by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact integral_condExp (ℱ.le i)
      · intro i hi
        exact integrable_condExp
    _ = μ[(fun ω ↦ X n ω ^ 2)] - μ[(fun ω ↦ X 0 ω ^ 2)] :=
      hX.sum_integral_sq_increment_eq_sub_secondMoment hXsq n
    _ = Var[fun ω ↦ X n ω - X 0 ω; μ] := by
      symm
      exact hX.variance_increment_eq_sub_secondMoment hXsq n

/-- For a square-integrable discrete-time martingale on a probability space, the expected
square variation at time `n` equals the second moment at time `n` minus the second moment
at time zero. -/
theorem integral_squareVariation_eq_sub_secondMoment [IsProbabilityMeasure μ]
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ) (n : ℕ) :
    μ[squareVariation X ℱ μ n] = μ[fun ω ↦ X n ω ^ 2] - μ[fun ω ↦ X 0 ω ^ 2] :=
  (integral_squareVariation_eq_variance hX hXsq n).trans
    (hX.variance_increment_eq_sub_secondMoment hXsq n)

open scoped NNReal

/-- For a real martingale with almost surely uniformly bounded increments on a
probability space, subtracting the initial value leaves the square variation unchanged almost
surely at each time. -/
lemma squareVariation_centered_ae_eq [SigmaFiniteFiltration μ ℱ]
    [IsProbabilityMeasure μ] (hX : Martingale X ℱ μ)
    {R : ℝ≥0} (hbdd : ∀ᵐ ω ∂μ, ∀ n, |X (n + 1) ω - X n ω| ≤ R) :
    ∀ n, ⟨centeredProcess X⟩[ℱ, μ] n =ᵐ[μ] ⟨X⟩[ℱ, μ] n := by
  intro n
  let Y : ℕ → Ω → ℝ := centeredProcess X
  have hY2 : ∀ k, Integrable (fun ω ↦ (Y k ω) ^ 2) μ := by
    intro k
    -- the centered deterministic-time stages are in `L²`, hence their squares are
    -- integrable.
    exact (memLp_two_iff_integrable_sq
      (((Martingale.centered (μ := μ) (ℱ := ℱ) hX).stronglyMeasurable k).mono
        (ℱ.le k)).aestronglyMeasurable).1
      (Martingale.memLp_two_centered_of_bdd_difference (μ := μ) (ℱ := ℱ) hX hbdd k)
  have hStep :
      ∀ i,
        μ[(fun ω ↦ (Y (i + 1) ω) ^ 2 - (Y i ω) ^ 2) | ℱ i] =ᵐ[μ]
          μ[(fun ω ↦ (X (i + 1) ω) ^ 2 - (X i ω) ^ 2) | ℱ i] := by
    intro i
    let increment : Ω → ℝ := fun ω ↦ X (i + 1) ω - X i ω
    let cross : Ω → ℝ := fun ω ↦ X 0 ω * increment ω
    let centeredDiff : Ω → ℝ := fun ω ↦ (Y (i + 1) ω) ^ 2 - (Y i ω) ^ 2
    let originalDiff : Ω → ℝ := fun ω ↦ (X (i + 1) ω) ^ 2 - (X i ω) ^ 2
    have hIncrementInt : Integrable increment μ :=
      (hX.integrable (i + 1)).sub (hX.integrable i)
    have hCrossInt : Integrable cross μ := by
      -- the cross term is the integrable initial value times a bounded increment.
      refine (hX.integrable 0).mul_bdd (c := R)
        (((hX.stronglyMeasurable (i + 1)).mono (ℱ.le (i + 1))).sub
          ((hX.stronglyMeasurable i).mono (ℱ.le i))).aestronglyMeasurable ?_
      filter_upwards [ae_all_iff.1 hbdd i] with ω hω
      simpa [increment, Real.norm_eq_abs] using hω
    have hCenteredDiffInt : Integrable centeredDiff μ :=
      (hY2 (i + 1)).sub (hY2 i)
    have hOriginalRewrite : originalDiff = centeredDiff + (2 : ℝ) • cross := by
      funext ω
      simp [originalDiff, centeredDiff, cross, increment, Y, centeredProcess]
      ring
    have hOriginalDiffInt : Integrable originalDiff μ := by
      rw [hOriginalRewrite]
      exact hCenteredDiffInt.add (hCrossInt.const_mul (2 : ℝ))
    have hIncrementZero :
        μ[increment | ℱ i] =ᵐ[μ] 0 := by
      -- martingale increments have zero conditional expectation.
      calc
        μ[increment | ℱ i] =ᵐ[μ] μ[X (i + 1) | ℱ i] - μ[X i | ℱ i] := by
          simpa [increment] using! condExp_sub (hX.integrable (i + 1)) (hX.integrable i) (ℱ i)
        _ =ᵐ[μ] X i - X i := by
          simpa using
            (hX.condExp_ae_eq (Nat.le_succ i)).sub (hX.condExp_ae_eq (le_rfl : i ≤ i))
        _ = 0 := by
          simp
    have hCrossZero :
        μ[cross | ℱ i] =ᵐ[μ] 0 := by
      -- the fixed initial value can be pulled out of the conditional expectation,
      -- leaving the zero-mean martingale increment.
      calc
        μ[cross | ℱ i] =ᵐ[μ] X 0 * μ[increment | ℱ i] := by
          simpa [cross] using!
            condExp_mul_of_stronglyMeasurable_left
              ((hX.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le i))) hCrossInt hIncrementInt
        _ =ᵐ[μ] X 0 * 0 := hIncrementZero.mono fun _ hω ↦ by simp [hω]
        _ = 0 := by
          simp
    have hCenteredRewrite : centeredDiff = originalDiff - (2 : ℝ) • cross := by
      funext ω
      simp [originalDiff, centeredDiff, cross, increment, Y, centeredProcess]
      ring
    calc
      μ[(fun ω ↦ (Y (i + 1) ω) ^ 2 - (Y i ω) ^ 2) | ℱ i] =ᵐ[μ]
          μ[centeredDiff | ℱ i] := by
            rfl
      _ =ᵐ[μ] μ[originalDiff - (2 : ℝ) • cross | ℱ i] := by
            exact condExp_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
              simp [hCenteredRewrite])
      _ =ᵐ[μ] μ[originalDiff | ℱ i] - μ[(2 : ℝ) • cross | ℱ i] := by
            exact condExp_sub hOriginalDiffInt ((hCrossInt).const_mul (2 : ℝ)) (ℱ i)
      _ =ᵐ[μ] μ[originalDiff | ℱ i] - (2 : ℝ) • μ[cross | ℱ i] := by
            exact Filter.EventuallyEq.rfl.sub (condExp_smul (2 : ℝ) cross (ℱ i))
      _ =ᵐ[μ] μ[originalDiff | ℱ i] - (2 : ℝ) • 0 := by
            exact (Filter.EventuallyEq.rfl.sub (hCrossZero.const_smul (2 : ℝ)))
      _ =ᵐ[μ] μ[(fun ω ↦ (X (i + 1) ω) ^ 2 - (X i ω) ^ 2) | ℱ i] := by
            simp [originalDiff]
  -- Compare the conditional expectations of the squared-process increments.
  simpa [predictablePart, Finset.sum_apply] using!
    eventuallyEq_sum (s := Finset.range n) fun i _ ↦ hStep i

/-- For a real martingale with almost surely uniformly bounded increments on a
probability space, the square-variation paths of the original and centered processes are almost
surely bounded above on the same event. -/
lemma bddAbove_squareVariation_centered_ae_iff [SigmaFiniteFiltration μ ℱ]
    [IsProbabilityMeasure μ] (hX : Martingale X ℱ μ)
    {R : ℝ≥0} (hbdd : ∀ᵐ ω ∂μ, ∀ n, |X (n + 1) ω - X n ω| ≤ R) :
    ∀ᵐ ω ∂μ,
      BddAbove (Set.range fun n ↦ ⟨centeredProcess X⟩[ℱ, μ] n ω) ↔
        BddAbove (Set.range fun n ↦ ⟨X⟩[ℱ, μ] n ω) := by
  have hEq :
      ∀ᵐ ω ∂μ, ∀ n, ⟨centeredProcess X⟩[ℱ, μ] n ω = ⟨X⟩[ℱ, μ] n ω := by
    -- upgrade the stagewise almost-everywhere equality to a single full-measure
    -- event where all deterministic times agree simultaneously.
    exact ae_all_iff.2 fun n ↦ squareVariation_centered_ae_eq (μ := μ) (ℱ := ℱ) hX hbdd n
  filter_upwards [hEq] with ω hω
  have hRange :
      Set.range (fun n ↦ ⟨centeredProcess X⟩[ℱ, μ] n ω) =
        Set.range fun n ↦ ⟨X⟩[ℱ, μ] n ω := by
    -- once the pointwise stage values match, the two ranges are literally equal.
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, by simpa using (hω n).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n, by simpa using hω n⟩
  simp [hRange]

end ProbabilityTheory

end
