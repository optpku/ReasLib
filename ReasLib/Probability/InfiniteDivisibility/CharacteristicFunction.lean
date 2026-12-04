/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.InfiniteDivisibility
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import ReasLib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
# Infinite divisibility of characteristic functions

A characteristic function on the real line is infinitely divisible if it has
a characteristic-function root of every positive integer order. Convolution
powers of probability laws become pointwise powers of characteristic functions,
so infinite divisibility of a law is equivalent to infinite divisibility of
its characteristic function. The module also proves bounds on characteristic
functions and on the change in their squared-modulus defect when the frequency
doubles.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 16.
-/

public section

open Filter MeasureTheory
open scoped Topology MeasureTheory ComplexConjugate

/-- A complex-valued function on `ℝ` is a characteristic function of a probability law when it is
the Fourier transform of some probability measure on `ℝ`. -/
@[expose] def IsCFP (φ : ℝ → ℂ) : Prop :=
  ∃ μ : ProbabilityMeasure ℝ, charFun μ = φ

/-- A function on `ℝ` is infinitely divisible in the characteristic-function sense if, for each
positive integer `n`, it is the pointwise `n`th power of the characteristic function of a
probability law on `ℝ`. -/
@[expose] def IsInfinitelyDivisibleCFP (φ : ℝ → ℂ) : Prop :=
  ∀ n : ℕ+, ∃ φn : ℝ → ℂ,
    IsCFP φn ∧ φ = fun t ↦ φn t ^ (n : ℕ)

namespace MeasureTheory.ProbabilityMeasure

/-- The characteristic function of a probability law on `ℝ` realizes the predicate `IsCFP`. -/
theorem isCFP_charFun (μ : ProbabilityMeasure ℝ) :
    IsCFP (charFun μ) :=
  ⟨μ, rfl⟩

/-- The characteristic function of the `n`th convolution power is the pointwise `n`th power of the
underlying characteristic function. -/
theorem charFun_pow (μ : ProbabilityMeasure ℝ) (n : ℕ) :
    charFun ((μ ^ n : ProbabilityMeasure ℝ) : Measure ℝ) = fun t ↦ charFun μ t ^ n := by
  induction n with
  | zero =>
      -- The zeroth convolution power is `δ₀`, whose characteristic function is `1`.
      funext t
      simp [one_eq_diracProba, diracProba]
  | succ n ih =>
      -- Convolution by one more factor multiplies by its characteristic function.
      funext t
      simp only [pow_succ, toMeasure_mul, charFun_conv, congrFun ih t]

-- Proof sketch: choose an `n`th convolution root from `exists_root`, then identify the
-- characteristic function of its convolution power with the `n`th pointwise power of the root
-- characteristic function using `charFun_pow`.
/-- The characteristic function of an infinitely divisible probability law is infinitely divisible
in the characteristic-function sense. -/
theorem charFun_isInfinitelyDivisible {μ : ProbabilityMeasure ℝ} (hμ : IsInfinitelyDivisible μ) :
    IsInfinitelyDivisibleCFP (charFun μ) := by
  intro n
  rcases hμ.exists_root n with ⟨ν, hν⟩
  refine ⟨charFun ν, isCFP_charFun ν, ?_⟩
  -- Proof comment: pass the chosen convolution root through `charFun_pow`.
  calc
    charFun μ = charFun ((ν ^ (n : ℕ) : ProbabilityMeasure ℝ) : Measure ℝ) := by rw [hν]
    _ = fun t ↦ charFun ν t ^ (n : ℕ) := charFun_pow ν (n : ℕ)

/-- When the convolution powers `ρs n ^ n` eventually equal `μ`, the corresponding pointwise
powers of the characteristic functions eventually equal `charFun μ` as functions. -/
theorem eventuallyEq_charFun_pow_of_eventually_pow_eq
    {μ : ProbabilityMeasure ℝ} {ρs : ℕ → ProbabilityMeasure ℝ}
    (hpowρ : ∀ᶠ n : ℕ in atTop, ρs n ^ n = μ) :
    ∀ᶠ n : ℕ in atTop,
      (fun s : ℝ ↦ charFun (ρs n : Measure ℝ) s ^ n) = charFun (μ : Measure ℝ) := by
  filter_upwards [hpowρ] with n hn
  simpa only [hn] using (charFun_pow (ρs n) n).symm

/-- If the `n`th convolution powers of `ρs n` are eventually `μ`,
then the powered characteristic functions converge pointwise to `charFun μ`. -/
theorem tendsto_charFun_pow_of_eventually_pow_eq
    {μ : ProbabilityMeasure ℝ} {ρs : ℕ → ProbabilityMeasure ℝ}
    (hpowρ : ∀ᶠ n : ℕ in atTop, ρs n ^ n = μ) :
    ∀ t : ℝ,
      Tendsto (fun n : ℕ ↦ charFun (ρs n : Measure ℝ) t ^ n) atTop
        (𝓝 (charFun (μ : Measure ℝ) t)) := by
  intro t
  have hEventually :
      (fun n : ℕ ↦ charFun (ρs n : Measure ℝ) t ^ n) =ᶠ[atTop]
        fun _ : ℕ ↦ charFun (μ : Measure ℝ) t := by
    filter_upwards [eventuallyEq_charFun_pow_of_eventually_pow_eq hpowρ] with n hn
    exact congrFun hn t
  exact Tendsto.congr' hEventually.symm tendsto_const_nhds

/-- The canonical embedding `ℝ → EuclideanSpace ℝ (Fin 1)`. -/
private noncomputable def realToEuclidean1 : ℝ → EuclideanSpace ℝ (Fin 1) :=
  fun t ↦ EuclideanSpace.single 0 t

/-- The unique coordinate map `EuclideanSpace ℝ (Fin 1) → ℝ`. -/
private def euclidean1ToReal : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0

/-- The canonical embedding `ℝ → EuclideanSpace ℝ (Fin 1)` is
measurable. -/
private lemma measurable_realToEuclidean1 : Measurable realToEuclidean1 := by
  have hsingle : Continuous fun t : ℝ ↦ (Pi.single (0 : Fin 1) t : Fin 1 → ℝ) := by
    refine _root_.continuous_pi ?_
    intro i
    fin_cases i
    simpa using (continuous_id' : Continuous fun t : ℝ ↦ t)
  change Measurable (WithLp.toLp 2 ∘ fun t : ℝ ↦ (Pi.single (0 : Fin 1) t : Fin 1 → ℝ))
  exact ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 1 => ℝ)).comp hsingle).measurable

/-- The canonical embedding is a.e.-measurable for every real
measure. -/
private lemma aemeasurable_realToEuclidean1 (μ : Measure ℝ) :
    AEMeasurable realToEuclidean1 μ :=
  measurable_realToEuclidean1.aemeasurable

/-- Pushing a real probability law along `realToEuclidean1` preserves its characteristic
function after reading the unique coordinate. -/
private lemma charFun_map_realToEuclidean1 (μ : ProbabilityMeasure ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    charFun (μ.map realToEuclidean1 : Measure (EuclideanSpace ℝ (Fin 1))) x =
      charFun (μ : Measure ℝ) (euclidean1ToReal x) := by
  change
    charFun (Measure.map realToEuclidean1 (μ : Measure ℝ)) x =
      charFun (μ : Measure ℝ) (euclidean1ToReal x)
  rw [MeasureTheory.charFun_apply, MeasureTheory.charFun_apply_real,
    MeasureTheory.integral_map (aemeasurable_realToEuclidean1 (μ : Measure ℝ)) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with t
  have hinner : inner ℝ (EuclideanSpace.single (0 : Fin 1) t) x = euclidean1ToReal x * t := by
    simpa [euclidean1ToReal, mul_comm] using
      (EuclideanSpace.inner_single_left (i := (0 : Fin 1)) t x)
  simp only [realToEuclidean1, hinner, Complex.ofReal_mul]

/-- If `χ` is a CFP, then `t ↦ χ t * conj (χ t)` is again a CFP. -/
private lemma isCFPMulConj {χ : ℝ → ℂ} (hχ : IsCFP χ) :
    IsCFP (fun t ↦ χ t * conj (χ t)) := by
  rcases hχ with ⟨μ, rfl⟩
  let ν : ProbabilityMeasure ℝ :=
    μ.map (fun x : ℝ ↦ (-1 : ℝ) * x)
  refine ⟨μ * ν, ?_⟩
  funext t
  have hν :
      charFun (ν : Measure ℝ) t = conj (charFun (μ : Measure ℝ) t) := by
    -- Proof comment: reflecting the law replaces `t` by `-t`, which conjugates the
    -- characteristic function.
    calc
      charFun (ν : Measure ℝ) t = charFun (μ : Measure ℝ) ((-1 : ℝ) * t) := by
        simpa only [ν, ProbabilityMeasure.toMeasure_map] using
          (MeasureTheory.charFun_map_mul (μ := (μ : Measure ℝ)) (-1) t)
      _ = charFun (μ : Measure ℝ) (-t) := by simp
      _ = conj (charFun (μ : Measure ℝ) t) := MeasureTheory.charFun_neg t
  calc
    charFun ((μ * ν : ProbabilityMeasure ℝ) : Measure ℝ) t
        = charFun (μ : Measure ℝ) t * charFun (ν : Measure ℝ) t := by
            simpa using
              (MeasureTheory.charFun_conv
                (μ := (μ : Measure ℝ)) (ν := (ν : Measure ℝ)) t)
    _ = charFun (μ : Measure ℝ) t * conj (charFun (μ : Measure ℝ) t) := by rw [hν]

/-- The doubled-frequency real-part defect of a CFP on `ℝ` is
controlled by the standard factor `4` bound. -/
private lemma oneSubReIsCFPTwoMulLeFourMul {χ : ℝ → ℂ}
    (hχ : IsCFP χ) (t : ℝ) :
    1 - Complex.re (χ (2 * t)) ≤ 4 * (1 - Complex.re (χ t)) := by
  rcases hχ with ⟨μ, rfl⟩
  let ν := μ.map realToEuclidean1
  have hraw :
      1 - Complex.re (charFun (ν : Measure (EuclideanSpace ℝ (Fin 1)))
          ((2 : ℝ) • realToEuclidean1 t)) ≤
        4 * (1 - Complex.re (charFun (ν : Measure (EuclideanSpace ℝ (Fin 1)))
          (realToEuclidean1 t))) := by
    simpa only [ν, ProbabilityMeasure.toMeasure_map] using
      (MeasureTheory.one_sub_re_charFun_two_smul_le_four_mul
        (P := (μ : Measure ℝ)) (X := realToEuclidean1) measurable_realToEuclidean1
        (realToEuclidean1 t))
  have htwo :
      charFun (ν : Measure (EuclideanSpace ℝ (Fin 1))) ((2 : ℝ) • realToEuclidean1 t) =
        charFun (μ : Measure ℝ) (2 * t) := by
    calc
      charFun (ν : Measure (EuclideanSpace ℝ (Fin 1))) ((2 : ℝ) • realToEuclidean1 t)
          = charFun (μ : Measure ℝ) (euclidean1ToReal ((2 : ℝ) • realToEuclidean1 t)) := by
              exact charFun_map_realToEuclidean1 μ ((2 : ℝ) • realToEuclidean1 t)
      _ = charFun (μ : Measure ℝ) (2 * t) := by
            simp [euclidean1ToReal, realToEuclidean1]
  have hone :
      charFun (ν : Measure (EuclideanSpace ℝ (Fin 1))) (realToEuclidean1 t) =
        charFun (μ : Measure ℝ) t := by
    calc
      charFun (ν : Measure (EuclideanSpace ℝ (Fin 1))) (realToEuclidean1 t)
          = charFun (μ : Measure ℝ) (euclidean1ToReal (realToEuclidean1 t)) := by
              exact charFun_map_realToEuclidean1 μ (realToEuclidean1 t)
      _ = charFun (μ : Measure ℝ) t := by
            simp [euclidean1ToReal, realToEuclidean1]
  rw [htwo, hone] at hraw
  simpa using hraw

end MeasureTheory.ProbabilityMeasure

/-- Doubling the frequency of a real characteristic function increases its squared-modulus
defect by at most a factor of four. -/
theorem IsCFP.one_sub_norm_sq_double_le {χ : ℝ → ℂ} (hχ : IsCFP χ) (t : ℝ) :
    1 - ‖χ (2 * t)‖ ^ 2 ≤ 4 * (1 - ‖χ t‖ ^ 2) := by
  have h := ProbabilityMeasure.oneSubReIsCFPTwoMulLeFourMul
    (ProbabilityMeasure.isCFPMulConj hχ) t
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] using h

/-- Every infinitely divisible characteristic function on `ℝ` comes
from an infinitely divisible probability law on `ℝ`. -/
theorem IsInfinitelyDivisibleCFP.exists_probabilityMeasure
    {φ : ℝ → ℂ} (hφ : IsInfinitelyDivisibleCFP φ) :
    ∃ μ : ProbabilityMeasure ℝ,
      charFun (μ : Measure ℝ) = φ ∧ MeasureTheory.ProbabilityMeasure.IsInfinitelyDivisible μ := by
  rcases hφ (1 : ℕ+) with ⟨φ1, hφ1cfp, hroot1⟩
  rcases hφ1cfp with ⟨μ, hμchar1⟩
  have hchar : charFun (μ : Measure ℝ) = φ := by
    funext t
    calc
      charFun (μ : Measure ℝ) t = φ1 t := by
        rw [hμchar1]
      _ = φ1 t ^ (1 : ℕ) := by
        simp
      _ = φ t := by
        simpa using (congrArg (fun f : ℝ → ℂ ↦ f t) hroot1).symm
  refine ⟨μ, hchar, ?_⟩
  refine ⟨?_⟩
  intro n
  rcases hφ n with ⟨φn, hφncfp, hrootn⟩
  rcases hφncfp with ⟨ν, hνchar⟩
  refine ⟨ν, ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_charFun
  funext t
  -- Proof comment: the `n`th CFP root of `φ` is the characteristic function of some `ν`, so
  -- `charFun_pow` identifies `ν ^ n` with `μ` after rewriting both sides to `φ`.
  calc
    charFun ((ν ^ (n : ℕ) : ProbabilityMeasure ℝ) : Measure ℝ) t
        = charFun (ν : Measure ℝ) t ^ (n : ℕ) := by
            simpa using
              congrArg (fun f : ℝ → ℂ ↦ f t) (ProbabilityMeasure.charFun_pow ν (n : ℕ))
    _ = φn t ^ (n : ℕ) := by
          rw [hνchar]
    _ = φ t := by
          simpa using (congrArg (fun f : ℝ → ℂ ↦ f t) hrootn).symm
    _ = charFun (μ : Measure ℝ) t := by
          rw [hchar]
