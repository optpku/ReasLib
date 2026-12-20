/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import ReasLib.MeasureTheory.Function.L2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The real Fourier basis of the unit interval

The constant function `1` and the positive-frequency sine and cosine modes scaled
by `√2` form an orthonormal system in real `L²([0, 1])`. Their span is dense,
so they give a Hilbert basis. The basis coordinates are inner products with the
normalized modes, and the resulting Fourier expansion converges in `L²`.

Using `√2` for the constant mode gives the corresponding pairwise orthogonal
trigonometric system.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 7.
-/

@[expose] public section

namespace RealFourier

open MeasureTheory Equiv
open scoped InnerProductSpace

noncomputable section

universe u

/-- Lebesgue measure restricted to the unit interval `[0,1]`. -/
def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- The real Hilbert space `L²([0,1], λ)`. -/
abbrev L2 :=
  ℝ →₂[unitIntervalMeasure] ℝ

/-- The sine function `Sₙ(x) = √2 sin (2π n x)` on the unit interval. -/
def sineFun (n : ℕ) : ℝ → ℝ :=
  fun x ↦ Real.sqrt 2 * Real.sin (2 * Real.pi * n * x)

/-- The cosine function `Cₙ(x) = √2 cos (2π n x)` on the unit interval. -/
def cosineFun (n : ℕ) : ℝ → ℝ :=
  fun x ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * n * x)

/-- The normalized constant Fourier mode on `[0,1]`. -/
def constantFun : ℝ → ℝ :=
  fun _ ↦ 1

-- Proof sketch: the trigonometric function `sineFun n` is continuous, hence strongly
-- measurable, and it is bounded on the compact interval `[0,1]`; finite measure then gives `L²`
-- integrability on `unitIntervalMeasure`.
/-- Each sine Fourier mode belongs to `L²([0,1], λ)`. -/
theorem sineFun_memLp (n : ℕ) :
    MemLp (sineFun n) 2 unitIntervalMeasure := by
  -- The sine mode is continuous, hence strongly measurable on the interval measure.
  change MemLp (sineFun n) 2 (volume.restrict (Set.Icc (0 : ℝ) 1))
  have hcont : Continuous (sineFun n) := by
    change Continuous (fun x : ℝ ↦ Real.sqrt 2 * Real.sin (2 * Real.pi * n * x))
    refine continuous_const.mul ?_
    refine Real.continuous_sin.comp ?_
    change Continuous (fun x : ℝ ↦ (2 * Real.pi * (n : ℝ)) * x)
    exact continuous_const.mul continuous_id
  -- Uniform boundedness by `√2` puts the function in every `Lᵖ` space over this finite measure.
  refine memLp_of_bounded
    (show ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1),
        sineFun n x ∈ Set.Icc (-Real.sqrt 2) (Real.sqrt 2) from ?_)
    hcont.aestronglyMeasurable 2
  filter_upwards [] with x
  have hsine := Real.sin_mem_Icc (2 * Real.pi * n * x)
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hleft : -Real.sqrt 2 ≤ Real.sqrt 2 * Real.sin (2 * Real.pi * n * x) := by
    nlinarith [hsine.1, hsqrt]
  have hright : Real.sqrt 2 * Real.sin (2 * Real.pi * n * x) ≤ Real.sqrt 2 := by
    nlinarith [hsine.2, hsqrt]
  exact ⟨by simpa [sineFun] using hleft, by simpa [sineFun] using hright⟩

-- Proof sketch: the trigonometric function `cosineFun n` is continuous and bounded on the
-- compact interval `[0,1]`, so it is square-integrable for the restricted Lebesgue measure.
/-- Each cosine Fourier mode belongs to `L²([0,1], λ)`. -/
theorem cosineFun_memLp (n : ℕ) :
    MemLp (cosineFun n) 2 unitIntervalMeasure := by
  -- The cosine mode is continuous, hence strongly measurable on the interval measure.
  change MemLp (cosineFun n) 2 (volume.restrict (Set.Icc (0 : ℝ) 1))
  have hcont : Continuous (cosineFun n) := by
    change Continuous (fun x : ℝ ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * n * x))
    refine continuous_const.mul ?_
    refine Real.continuous_cos.comp ?_
    change Continuous (fun x : ℝ ↦ (2 * Real.pi * (n : ℝ)) * x)
    exact continuous_const.mul continuous_id
  -- Uniform boundedness by `√2` gives square integrability on `[0,1]`.
  refine memLp_of_bounded
    (show ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1),
        cosineFun n x ∈ Set.Icc (-Real.sqrt 2) (Real.sqrt 2) from ?_)
    hcont.aestronglyMeasurable 2
  filter_upwards [] with x
  have hcos := Real.cos_mem_Icc (2 * Real.pi * n * x)
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hleft : -Real.sqrt 2 ≤ Real.sqrt 2 * Real.cos (2 * Real.pi * n * x) := by
    nlinarith [hcos.1, hsqrt]
  have hright : Real.sqrt 2 * Real.cos (2 * Real.pi * n * x) ≤ Real.sqrt 2 := by
    nlinarith [hcos.2, hsqrt]
  exact ⟨by simpa [cosineFun] using hleft, by simpa [cosineFun] using hright⟩

-- Proof sketch: the constant function `1` is measurable and bounded on a finite-measure space,
-- so its square is integrable on `[0,1]`.
/-- The constant Fourier mode belongs to `L²([0,1], λ)`. -/
theorem constantFun_memLp :
    MemLp constantFun 2 unitIntervalMeasure := by
  change MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Set.Icc (0 : ℝ) 1))
  exact memLp_const 1

/-- The `L²` class of the sine mode `Sₙ`. -/
def sine (n : ℕ) : L2 :=
  (sineFun_memLp n).toLp (sineFun n)

/-- The `L²` class of the cosine mode `Cₙ`. -/
def cosine (n : ℕ) : L2 :=
  (cosineFun_memLp n).toLp (cosineFun n)

/-- The normalized constant mode in `L²([0,1], λ)`. -/
def constant : L2 :=
  constantFun_memLp.toLp constantFun

/-- The constant mode satisfies `C₀ = √2 · 1`. -/
theorem cosine_zero_eq_smul_constant :
    cosine 0 = Real.sqrt 2 • constant := by
  -- Both `L²` classes come from the same pointwise function on `[0,1]`.
  rw [cosine, constant, ← constantFun_memLp.toLp_const_smul (Real.sqrt 2)]
  refine (MemLp.toLp_eq_toLp_iff (cosineFun_memLp 0)
    (constantFun_memLp.const_smul (Real.sqrt 2))).2 ?_
  filter_upwards [] with x
  simp [cosineFun, constantFun]

/-- Indices for the trigonometric family `C₀, Sₙ, Cₙ` with `n ≥ 1`. -/
inductive Mode
  | constant
  | sine (n : ℕ)
  | cosine (n : ℕ)
deriving DecidableEq

/-- The trigonometric family `C₀, Sₙ, Cₙ` in `L²([0,1], λ)`, indexed so that `sine n`
and `cosine n` correspond to the positive frequencies `n + 1`. -/
def trigonometricSystem : Mode → L2
  | .constant => cosine 0
  | .sine n => sine (n + 1)
  | .cosine n => cosine (n + 1)

/-- The normalized orthonormal trigonometric system `1, Sₙ, Cₙ` in `L²([0,1], λ)`, indexed so
that `sine n` and `cosine n` correspond to the positive frequencies `n + 1`. -/
def normalizedSystem : Mode → L2
  | .constant => constant
  | .sine n => sine (n + 1)
  | .cosine n => cosine (n + 1)

/-- Integrating against `unitIntervalMeasure` is the same as interval
integration on `0..1`. -/
lemma integral_unitIntervalMeasure_eq_intervalIntegral {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : ℝ → E) :
    ∫ x, g x ∂unitIntervalMeasure = ∫ x in 0..1, g x := by
  -- Replace the `Icc` restriction by the a.e.-equal `Ioc` restriction used by interval integrals.
  have hrestrict : volume.restrict (Set.Ioc (0 : ℝ) 1) = volume.restrict (Set.Icc (0 : ℝ) 1) :=
    restrict_Ioc_eq_restrict_Icc
  rw [unitIntervalMeasure, ← hrestrict, intervalIntegral.integral_of_le zero_le_one]

/-- Pairing an explicit `L²` representative with an arbitrary
`L²([0,1], λ)` function is computed by an interval integral on `0..1`. -/
lemma inner_toLp_eq_intervalIntegral {g : ℝ → ℝ} (hg : MemLp g 2 unitIntervalMeasure)
    (f : L2) :
    ⟪hg.toLp g, f⟫_ℝ = ∫ x in 0..1, g x * f x := by
  rw [MeasureTheory.L2.inner_eq_integral_mul, ← integral_unitIntervalMeasure_eq_intervalIntegral]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

/-- The inner product of two explicit `L²` representatives is computed
by the corresponding interval integral on `0..1`. -/
lemma inner_toLp_toLp_eq_intervalIntegral {f g : ℝ → ℝ}
    (hf : MemLp f 2 unitIntervalMeasure) (hg : MemLp g 2 unitIntervalMeasure) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x in 0..1, f x * g x := by
  rw [MeasureTheory.inner_toLp_eq_integral_mul hf hg,
    integral_unitIntervalMeasure_eq_intervalIntegral]

/-- Every nonzero integer Fourier sine mode has zero integral on
`[0,1]`. -/
private lemma integral_sin_two_pi_int_eq_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ x in 0..1, Real.sin (2 * Real.pi * k * x) = 0 := by
  have hc : (2 * Real.pi * (k : ℝ)) ≠ 0 := by
    refine mul_ne_zero ?_ (Int.cast_ne_zero.mpr hk)
    positivity
  -- Rescale the interval once so the endpoint values reduce to integer multiples of `2π`.
  have hmul :
      (2 * Real.pi * (k : ℝ)) * ∫ x in 0..1, Real.sin (x * (2 * Real.pi * (k : ℝ))) =
        ∫ x in 0..2 * Real.pi * (k : ℝ), Real.sin x := by
    simpa only [zero_mul, one_mul] using
      (intervalIntegral.mul_integral_comp_mul_right
        (a := (0 : ℝ)) (b := 1) (f := Real.sin) (2 * Real.pi * (k : ℝ)))
  have hzero :
      (2 * Real.pi * (k : ℝ)) * ∫ x in 0..1, Real.sin (x * (2 * Real.pi * (k : ℝ))) = 0 := by
    rw [hmul, integral_sin]
    have hcos : Real.cos (2 * Real.pi * (k : ℝ)) = 1 := by
      simpa only [mul_comm (2 * Real.pi)] using Real.cos_int_mul_two_pi k
    simp [Real.cos_zero, hcos]
  have hrew :
      ∫ x in 0..1, Real.sin (2 * Real.pi * k * x) =
        ∫ x in 0..1, Real.sin (x * (2 * Real.pi * (k : ℝ))) := by
    refine intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall ?_
    intro x hx
    congr 1
    ring
  rw [hrew]
  exact (mul_eq_zero.mp hzero).resolve_left hc

/-- Every nonzero integer Fourier cosine mode has zero integral on
`[0,1]`. -/
private lemma integral_cos_two_pi_int_eq_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ x in 0..1, Real.cos (2 * Real.pi * k * x) = 0 := by
  have hc : (2 * Real.pi * (k : ℝ)) ≠ 0 := by
    refine mul_ne_zero ?_ (Int.cast_ne_zero.mpr hk)
    positivity
  -- Rescale the interval once so the endpoint values reduce to integer multiples of `2π`.
  have hmul :
      (2 * Real.pi * (k : ℝ)) * ∫ x in 0..1, Real.cos (x * (2 * Real.pi * (k : ℝ))) =
        ∫ x in 0..2 * Real.pi * (k : ℝ), Real.cos x := by
    simpa only [zero_mul, one_mul] using
      (intervalIntegral.mul_integral_comp_mul_right
        (a := (0 : ℝ)) (b := 1) (f := Real.cos) (2 * Real.pi * (k : ℝ)))
  have hzero :
      (2 * Real.pi * (k : ℝ)) * ∫ x in 0..1, Real.cos (x * (2 * Real.pi * (k : ℝ))) = 0 := by
    rw [hmul, integral_cos]
    have hsin : Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
      simpa [two_mul, mul_assoc, mul_left_comm, mul_comm] using Real.sin_int_mul_pi (2 * k)
    simp [Real.sin_zero, hsin]
  have hrew :
      ∫ x in 0..1, Real.cos (2 * Real.pi * k * x) =
        ∫ x in 0..1, Real.cos (x * (2 * Real.pi * (k : ℝ))) := by
    refine intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall ?_
    intro x hx
    congr 1
    ring
  rw [hrew]
  exact (mul_eq_zero.mp hzero).resolve_left hc

/-- The constant mode has unit norm in `L²([0,1], λ)`. -/
private lemma fourierConstant_inner_fourierConstant :
    ⟪constant, constant⟫_ℝ = 1 := by
  -- The constant mode is represented by the constant function `1` on `[0,1]`.
  rw [constant,
    inner_toLp_toLp_eq_intervalIntegral constantFun_memLp constantFun_memLp]
  simp [constantFun]

/-- The constant mode is orthogonal to every positive sine mode. -/
private lemma fourierConstant_inner_fourierSine (n : ℕ) (hn : n ≠ 0) :
    ⟪constant, sine n⟫_ℝ = 0 := by
  -- Rewrite the inner product as an interval integral and use the zero-average identity.
  rw [constant, sine,
    inner_toLp_toLp_eq_intervalIntegral constantFun_memLp (sineFun_memLp n)]
  simp [constantFun, sineFun, intervalIntegral.integral_const_mul]
  exact integral_sin_two_pi_int_eq_zero (by exact_mod_cast hn)

/-- The constant mode is orthogonal to every positive cosine mode. -/
private lemma fourierConstant_inner_fourierCosine (n : ℕ) (hn : n ≠ 0) :
    ⟪constant, cosine n⟫_ℝ = 0 := by
  -- The nonconstant cosine modes also integrate to zero on `[0,1]`.
  rw [constant, cosine,
    inner_toLp_toLp_eq_intervalIntegral constantFun_memLp (cosineFun_memLp n)]
  simp [constantFun, cosineFun, intervalIntegral.integral_const_mul]
  exact integral_cos_two_pi_int_eq_zero (by exact_mod_cast hn)

/-- Positive sine modes have Kronecker-delta inner products. -/
private lemma fourierSine_inner_fourierSine (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    ⟪sine m, sine n⟫_ℝ = if m = n then 1 else 0 := by
  -- Rewrite the `L²` inner product as an interval integral of the pointwise sine product.
  rw [sine, sine,
    inner_toLp_toLp_eq_intervalIntegral (sineFun_memLp m) (sineFun_memLp n)]
  by_cases hmn : m = n
  · -- On the diagonal, the product-to-sum identity reduces the integrand to `1 - cos`.
    subst m
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hsumNat : 0 < n + n := add_pos hn' hn'
    have hsum : (((n + n : ℕ) : ℤ)) ≠ 0 := by
      exact_mod_cast hsumNat.ne'
    have hrewrite :
        ∫ x in 0..1, sineFun n x * sineFun n x =
          ∫ x in 0..1, (1 - Real.cos (2 * Real.pi * (n + n) * x)) := by
      refine intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall ?_
      intro x hx
      have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by positivity)]
      calc
        sineFun n x * sineFun n x
            = (Real.sqrt 2 * Real.sqrt 2) *
                (Real.sin (2 * Real.pi * n * x) * Real.sin (2 * Real.pi * n * x)) := by
                dsimp [sineFun]
                ring
        _ = 2 * Real.sin (2 * Real.pi * n * x) * Real.sin (2 * Real.pi * n * x) := by
              rw [hsqrt]
              ring
        _ = Real.cos ((2 * Real.pi * n * x) - (2 * Real.pi * n * x)) -
              Real.cos ((2 * Real.pi * n * x) + (2 * Real.pi * n * x)) := by
                simpa using Real.two_mul_sin_mul_sin (2 * Real.pi * n * x) (2 * Real.pi * n * x)
        _ = 1 - Real.cos (2 * Real.pi * (n + n) * x) := by
              simp only [sub_self, Real.cos_zero]
              rw [show 2 * Real.pi * n * x + 2 * Real.pi * n * x =
                  2 * Real.pi * (n + n) * x by push_cast; ring]
    have hcosInt :
        IntervalIntegrable (fun x : ℝ ↦ Real.cos (2 * Real.pi * (n + n) * x)) volume 0 1 := by
      refine (Real.continuous_cos.comp ?_).intervalIntegrable 0 1
      exact continuous_const.mul continuous_id
    have hcosZero :
        ∫ x in 0..1, Real.cos (2 * Real.pi * (n + n) * x) = 0 := by
      simpa [Nat.cast_add] using integral_cos_two_pi_int_eq_zero hsum
    rw [hrewrite, intervalIntegral.integral_sub]
    · rw [hcosZero]
      norm_num
    · exact intervalIntegrable_const
    · exact hcosInt
  · -- Off the diagonal, the product-to-sum identity yields two nonzero cosine frequencies.
    have hsub : ((m : ℤ) - n) ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast hmn
    have hsum : ((m : ℤ) + n) ≠ 0 := by
      have hmz : (0 : ℤ) < m := by
        exact_mod_cast Nat.pos_of_ne_zero hm
      have hnz : (0 : ℤ) < n := by
        exact_mod_cast Nat.pos_of_ne_zero hn
      linarith
    have hrewrite :
        ∫ x in 0..1, sineFun m x * sineFun n x =
          ∫ x in 0..1,
            (Real.cos (2 * Real.pi * (((m : ℤ) - n : ℤ) : ℝ) * x) -
              Real.cos (2 * Real.pi * (((m : ℤ) + n : ℤ) : ℝ) * x)) := by
      refine intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall ?_
      intro x hx
      have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by positivity)]
      calc
        sineFun m x * sineFun n x
            = (Real.sqrt 2 * Real.sqrt 2) *
                (Real.sin (2 * Real.pi * m * x) * Real.sin (2 * Real.pi * n * x)) := by
                dsimp [sineFun]
                ring
        _ = 2 * Real.sin (2 * Real.pi * m * x) * Real.sin (2 * Real.pi * n * x) := by
              rw [hsqrt]
              ring
        _ = Real.cos ((2 * Real.pi * m * x) - (2 * Real.pi * n * x)) -
              Real.cos ((2 * Real.pi * m * x) + (2 * Real.pi * n * x)) := by
                simpa using Real.two_mul_sin_mul_sin (2 * Real.pi * m * x) (2 * Real.pi * n * x)
        _ = Real.cos (2 * Real.pi * (((m : ℤ) - n : ℤ) : ℝ) * x) -
              Real.cos (2 * Real.pi * (((m : ℤ) + n : ℤ) : ℝ) * x) := by
              congr 2
              · simp [sub_eq_add_neg]
                ring
              · simp [Int.cast_add]
                ring
    have hcosSub :
        IntervalIntegrable
          (fun x : ℝ ↦ Real.cos (2 * Real.pi * (((m : ℤ) - n : ℤ) : ℝ) * x)) volume 0 1 := by
      refine (Real.continuous_cos.comp ?_).intervalIntegrable 0 1
      exact continuous_const.mul continuous_id
    have hcosSum :
        IntervalIntegrable
          (fun x : ℝ ↦ Real.cos (2 * Real.pi * (((m : ℤ) + n : ℤ) : ℝ) * x)) volume 0 1 := by
      refine (Real.continuous_cos.comp ?_).intervalIntegrable 0 1
      exact continuous_const.mul continuous_id
    have hcosSubZero :
        ∫ x in 0..1, Real.cos (2 * Real.pi * (((m : ℤ) - n : ℤ) : ℝ) * x) = 0 := by
      exact integral_cos_two_pi_int_eq_zero hsub
    have hcosSumZero :
        ∫ x in 0..1, Real.cos (2 * Real.pi * (((m : ℤ) + n : ℤ) : ℝ) * x) = 0 := by
      exact integral_cos_two_pi_int_eq_zero hsum
    rw [hrewrite, intervalIntegral.integral_sub]
    · rw [hcosSubZero, hcosSumZero]
      simp [hmn]
    · exact hcosSub
    · exact hcosSum

/-- Positive cosine modes have Kronecker-delta inner products. -/
private lemma fourierCosine_inner_fourierCosine (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    ⟪cosine m, cosine n⟫_ℝ = if m = n then 1 else 0 := by
  -- Rewrite the `L²` inner product as an interval integral of the pointwise cosine product.
  rw [cosine, cosine,
    inner_toLp_toLp_eq_intervalIntegral (cosineFun_memLp m) (cosineFun_memLp n)]
  by_cases hmn : m = n
  · -- On the diagonal, the product-to-sum identity reduces the integrand to `1 + cos`.
    subst m
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hsumNat : 0 < n + n := add_pos hn' hn'
    have hsum : (((n + n : ℕ) : ℤ)) ≠ 0 := by
      exact_mod_cast hsumNat.ne'
    have hrewrite :
        ∫ x in 0..1, cosineFun n x * cosineFun n x =
          ∫ x in 0..1, (1 + Real.cos (2 * Real.pi * (n + n) * x)) := by
      refine intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall ?_
      intro x hx
      have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by positivity)]
      calc
        cosineFun n x * cosineFun n x
            = (Real.sqrt 2 * Real.sqrt 2) *
                (Real.cos (2 * Real.pi * n * x) * Real.cos (2 * Real.pi * n * x)) := by
                dsimp [cosineFun]
                ring
        _ = 2 * Real.cos (2 * Real.pi * n * x) * Real.cos (2 * Real.pi * n * x) := by
              rw [hsqrt]
              ring
        _ = Real.cos ((2 * Real.pi * n * x) - (2 * Real.pi * n * x)) +
              Real.cos ((2 * Real.pi * n * x) + (2 * Real.pi * n * x)) := by
                simpa using Real.two_mul_cos_mul_cos (2 * Real.pi * n * x) (2 * Real.pi * n * x)
        _ = 1 + Real.cos (2 * Real.pi * (n + n) * x) := by
              simp only [sub_self, Real.cos_zero]
              rw [show 2 * Real.pi * n * x + 2 * Real.pi * n * x =
                  2 * Real.pi * (n + n) * x by push_cast; ring]
    have hcosInt :
        IntervalIntegrable (fun x : ℝ ↦ Real.cos (2 * Real.pi * (n + n) * x)) volume 0 1 := by
      refine (Real.continuous_cos.comp ?_).intervalIntegrable 0 1
      exact continuous_const.mul continuous_id
    have hcosZero :
        ∫ x in 0..1, Real.cos (2 * Real.pi * (n + n) * x) = 0 := by
      simpa [Nat.cast_add] using integral_cos_two_pi_int_eq_zero hsum
    rw [hrewrite, intervalIntegral.integral_add]
    · rw [hcosZero]
      norm_num
    · exact intervalIntegrable_const
    · exact hcosInt
  · -- Off the diagonal, the product-to-sum identity yields two nonzero cosine frequencies.
    have hsub : ((m : ℤ) - n) ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast hmn
    have hsum : ((m : ℤ) + n) ≠ 0 := by
      have hmz : (0 : ℤ) < m := by
        exact_mod_cast Nat.pos_of_ne_zero hm
      have hnz : (0 : ℤ) < n := by
        exact_mod_cast Nat.pos_of_ne_zero hn
      linarith
    have hrewrite :
        ∫ x in 0..1, cosineFun m x * cosineFun n x =
          ∫ x in 0..1,
            (Real.cos (2 * Real.pi * (((m : ℤ) - n : ℤ) : ℝ) * x) +
              Real.cos (2 * Real.pi * (((m : ℤ) + n : ℤ) : ℝ) * x)) := by
      refine intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall ?_
      intro x hx
      have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by positivity)]
      calc
        cosineFun m x * cosineFun n x
            = (Real.sqrt 2 * Real.sqrt 2) *
                (Real.cos (2 * Real.pi * m * x) * Real.cos (2 * Real.pi * n * x)) := by
                dsimp [cosineFun]
                ring
        _ = 2 * Real.cos (2 * Real.pi * m * x) * Real.cos (2 * Real.pi * n * x) := by
              rw [hsqrt]
              ring
        _ = Real.cos ((2 * Real.pi * m * x) - (2 * Real.pi * n * x)) +
              Real.cos ((2 * Real.pi * m * x) + (2 * Real.pi * n * x)) := by
                simpa using Real.two_mul_cos_mul_cos (2 * Real.pi * m * x) (2 * Real.pi * n * x)
        _ = Real.cos (2 * Real.pi * (((m : ℤ) - n : ℤ) : ℝ) * x) +
              Real.cos (2 * Real.pi * (((m : ℤ) + n : ℤ) : ℝ) * x) := by
              congr 2
              · simp [sub_eq_add_neg]
                ring
              · simp [Int.cast_add]
                ring
    have hcosSub :
        IntervalIntegrable
          (fun x : ℝ ↦ Real.cos (2 * Real.pi * (((m : ℤ) - n : ℤ) : ℝ) * x)) volume 0 1 := by
      refine (Real.continuous_cos.comp ?_).intervalIntegrable 0 1
      exact continuous_const.mul continuous_id
    have hcosSum :
        IntervalIntegrable
          (fun x : ℝ ↦ Real.cos (2 * Real.pi * (((m : ℤ) + n : ℤ) : ℝ) * x)) volume 0 1 := by
      refine (Real.continuous_cos.comp ?_).intervalIntegrable 0 1
      exact continuous_const.mul continuous_id
    have hcosSubZero :
        ∫ x in 0..1, Real.cos (2 * Real.pi * (((m : ℤ) - n : ℤ) : ℝ) * x) = 0 := by
      exact integral_cos_two_pi_int_eq_zero hsub
    have hcosSumZero :
        ∫ x in 0..1, Real.cos (2 * Real.pi * (((m : ℤ) + n : ℤ) : ℝ) * x) = 0 := by
      exact integral_cos_two_pi_int_eq_zero hsum
    rw [hrewrite, intervalIntegral.integral_add]
    · rw [hcosSubZero, hcosSumZero]
      simp [hmn]
    · exact hcosSub
    · exact hcosSum

/-- Positive sine and cosine modes are orthogonal. -/
private lemma fourierSine_inner_fourierCosine (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    ⟪sine m, cosine n⟫_ℝ = 0 := by
  -- Rewrite the mixed inner product as an interval integral and reduce it to sine averages.
  rw [sine, cosine,
    inner_toLp_toLp_eq_intervalIntegral (sineFun_memLp m) (cosineFun_memLp n)]
  by_cases hmn : m = n
  · -- On the diagonal, the mixed product reduces to a single nonzero sine frequency.
    subst m
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hsumNat : 0 < n + n := add_pos hn' hn'
    have hsum : (((n + n : ℕ) : ℤ)) ≠ 0 := by
      exact_mod_cast hsumNat.ne'
    have hrewrite :
        ∫ x in 0..1, sineFun n x * cosineFun n x =
          ∫ x in 0..1, Real.sin (2 * Real.pi * (n + n) * x) := by
      refine intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall ?_
      intro x hx
      have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by positivity)]
      calc
        sineFun n x * cosineFun n x
            = (Real.sqrt 2 * Real.sqrt 2) *
                (Real.sin (2 * Real.pi * n * x) * Real.cos (2 * Real.pi * n * x)) := by
                dsimp [sineFun, cosineFun]
                ring
        _ = 2 * Real.sin (2 * Real.pi * n * x) * Real.cos (2 * Real.pi * n * x) := by
              rw [hsqrt]
              ring
        _ = Real.sin ((2 * Real.pi * n * x) - (2 * Real.pi * n * x)) +
              Real.sin ((2 * Real.pi * n * x) + (2 * Real.pi * n * x)) := by
                simpa using Real.two_mul_sin_mul_cos (2 * Real.pi * n * x) (2 * Real.pi * n * x)
        _ = Real.sin (2 * Real.pi * (n + n) * x) := by
              simp only [sub_self, Real.sin_zero, zero_add]
              rw [show 2 * Real.pi * n * x + 2 * Real.pi * n * x =
                  2 * Real.pi * (n + n) * x by push_cast; ring]
    rw [hrewrite]
    simpa [Nat.cast_add] using integral_sin_two_pi_int_eq_zero hsum
  · -- Off the diagonal, the product-to-sum identity yields two nonzero sine frequencies.
    have hsub : ((m : ℤ) - n) ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast hmn
    have hsum : ((m : ℤ) + n) ≠ 0 := by
      have hmz : (0 : ℤ) < m := by
        exact_mod_cast Nat.pos_of_ne_zero hm
      have hnz : (0 : ℤ) < n := by
        exact_mod_cast Nat.pos_of_ne_zero hn
      linarith
    have hrewrite :
        ∫ x in 0..1, sineFun m x * cosineFun n x =
          ∫ x in 0..1,
            (Real.sin (2 * Real.pi * (((m : ℤ) - n : ℤ) : ℝ) * x) +
              Real.sin (2 * Real.pi * (((m : ℤ) + n : ℤ) : ℝ) * x)) := by
      refine intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall ?_
      intro x hx
      have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by positivity)]
      calc
        sineFun m x * cosineFun n x
            = (Real.sqrt 2 * Real.sqrt 2) *
                (Real.sin (2 * Real.pi * m * x) * Real.cos (2 * Real.pi * n * x)) := by
                dsimp [sineFun, cosineFun]
                ring
        _ = 2 * Real.sin (2 * Real.pi * m * x) * Real.cos (2 * Real.pi * n * x) := by
              rw [hsqrt]
              ring
        _ = Real.sin ((2 * Real.pi * m * x) - (2 * Real.pi * n * x)) +
              Real.sin ((2 * Real.pi * m * x) + (2 * Real.pi * n * x)) := by
                simpa using Real.two_mul_sin_mul_cos (2 * Real.pi * m * x) (2 * Real.pi * n * x)
        _ = Real.sin (2 * Real.pi * (((m : ℤ) - n : ℤ) : ℝ) * x) +
              Real.sin (2 * Real.pi * (((m : ℤ) + n : ℤ) : ℝ) * x) := by
              congr 2
              · simp [sub_eq_add_neg]
                ring
              · simp [Int.cast_add]
                ring
    have hsinSub :
        IntervalIntegrable
          (fun x : ℝ ↦ Real.sin (2 * Real.pi * (((m : ℤ) - n : ℤ) : ℝ) * x)) volume 0 1 := by
      refine (Real.continuous_sin.comp ?_).intervalIntegrable 0 1
      exact continuous_const.mul continuous_id
    have hsinSum :
        IntervalIntegrable
          (fun x : ℝ ↦ Real.sin (2 * Real.pi * (((m : ℤ) + n : ℤ) : ℝ) * x)) volume 0 1 := by
      refine (Real.continuous_sin.comp ?_).intervalIntegrable 0 1
      exact continuous_const.mul continuous_id
    have hsinSubZero :
        ∫ x in 0..1, Real.sin (2 * Real.pi * (((m : ℤ) - n : ℤ) : ℝ) * x) = 0 := by
      exact integral_sin_two_pi_int_eq_zero hsub
    have hsinSumZero :
        ∫ x in 0..1, Real.sin (2 * Real.pi * (((m : ℤ) + n : ℤ) : ℝ) * x) = 0 := by
      exact integral_sin_two_pi_int_eq_zero hsum
    rw [hrewrite, intervalIntegral.integral_add]
    · rw [hsinSubZero, hsinSumZero]
      simp
    · exact hsinSub
    · exact hsinSum

/-- Positive Fourier characters have the expected cosine real part. -/
private lemma positiveFourierCharacter_re (n : ℕ) (x : ℝ) :
    RCLike.re (fourier (Int.ofNat (n + 1)) (x : AddCircle (1 : ℝ))) =
      Real.cos (2 * Real.pi * (n + 1) * x) := by
  -- The positive-frequency character is `cos + i sin`.
  rw [fourier_coe_apply]
  have h1 : 2 * ↑Real.pi * Complex.I * ↑(Int.ofNat (n + 1)) * ↑x / (1 : ℝ) =
      ↑(2 * Real.pi * (n + 1) * x) * Complex.I := by
    norm_num
    ring
  rw [h1]
  simpa using (Complex.exp_ofReal_mul_I_re (2 * Real.pi * (n + 1) * x))

/-- Positive Fourier characters have the expected sine imaginary part. -/
private lemma positiveFourierCharacter_im (n : ℕ) (x : ℝ) :
    RCLike.im (fourier (Int.ofNat (n + 1)) (x : AddCircle (1 : ℝ))) =
      Real.sin (2 * Real.pi * (n + 1) * x) := by
  -- The imaginary part is the sine mode.
  rw [fourier_coe_apply]
  have h1 : 2 * ↑Real.pi * Complex.I * ↑(Int.ofNat (n + 1)) * ↑x / (1 : ℝ) =
      ↑(2 * Real.pi * (n + 1) * x) * Complex.I := by
    norm_num
    ring
  rw [h1]
  simpa using (Complex.exp_ofReal_mul_I_im (2 * Real.pi * (n + 1) * x))

/-- Negative Fourier characters keep the cosine real part. -/
private lemma negativeFourierCharacter_re (n : ℕ) (x : ℝ) :
    RCLike.re (fourier (-(Int.ofNat (n + 1))) (x : AddCircle (1 : ℝ))) =
      Real.cos (2 * Real.pi * (n + 1) * x) := by
  change (fourier (-(Int.ofNat (n + 1))) (x : AddCircle (1 : ℝ))).re = _
  rw [fourier_neg, Complex.conj_re]
  exact positiveFourierCharacter_re n x

/-- Negative Fourier characters negate the sine imaginary part. -/
private lemma negativeFourierCharacter_im (n : ℕ) (x : ℝ) :
    RCLike.im (fourier (-(Int.ofNat (n + 1))) (x : AddCircle (1 : ℝ))) =
      -Real.sin (2 * Real.pi * (n + 1) * x) := by
  change (fourier (-(Int.ofNat (n + 1))) (x : AddCircle (1 : ℝ))).im = _
  rw [fourier_neg, Complex.conj_im]
  exact congrArg Neg.neg (positiveFourierCharacter_im n x)

/-- The normalized real trigonometric modes have the expected
Kronecker-delta inner products. -/
private lemma normalizedModesInner_eq_kronecker (i j : Mode) :
    ⟪normalizedSystem i, normalizedSystem j⟫_ℝ =
      if i = j then 1 else 0 := by
  -- Evaluate the nine constant/sine/cosine cases using the branchwise orthogonality lemmas.
  cases i with
  | constant =>
      cases j with
      | constant =>
          simpa [normalizedSystem] using fourierConstant_inner_fourierConstant
      | sine n =>
          simpa [normalizedSystem] using
            fourierConstant_inner_fourierSine (n + 1) (Nat.succ_ne_zero n)
      | cosine n =>
          simpa [normalizedSystem] using
            fourierConstant_inner_fourierCosine (n + 1) (Nat.succ_ne_zero n)
  | sine m =>
      cases j with
      | constant =>
          simpa [normalizedSystem, inner_eq_zero_symm] using
            fourierConstant_inner_fourierSine (m + 1) (Nat.succ_ne_zero m)
      | sine n =>
          simpa [normalizedSystem] using
            fourierSine_inner_fourierSine (m + 1) (n + 1) (Nat.succ_ne_zero m) (Nat.succ_ne_zero n)
      | cosine n =>
          simpa [normalizedSystem] using
            fourierSine_inner_fourierCosine (m + 1) (n + 1) (Nat.succ_ne_zero m) (Nat.succ_ne_zero n)
  | cosine m =>
      cases j with
      | constant =>
          simpa [normalizedSystem, inner_eq_zero_symm] using
            fourierConstant_inner_fourierCosine (m + 1) (Nat.succ_ne_zero m)
      | sine n =>
          simpa [normalizedSystem, inner_eq_zero_symm] using
            fourierSine_inner_fourierCosine (n + 1) (m + 1) (Nat.succ_ne_zero n) (Nat.succ_ne_zero m)
      | cosine n =>
          simpa [normalizedSystem] using
            fourierCosine_inner_fourierCosine (m + 1) (n + 1) (Nat.succ_ne_zero m) (Nat.succ_ne_zero n)

-- Proof sketch: compute the inner products by integrating products of sines and cosines on
-- `[0,1]`, then use the standard trigonometric orthogonality identities and the chosen
-- normalization constants.
/-- The normalized system `1, Sₙ, Cₙ` with `n ≥ 1` is orthonormal in
`L²([0,1], λ)`. -/
theorem normalizedSystem_orthonormal :
    Orthonormal ℝ normalizedSystem := by
  -- The Kronecker-delta inner-product formula is exactly the orthonormality criterion.
  rw [orthonormal_iff_ite]
  intro i j
  exact normalizedModesInner_eq_kronecker i j

/-- Orthogonality to the normalized trigonometric span forces the
constant, cosine, and sine interval integrals on `[0,1]` to vanish. -/
private lemma orthogonalIntervalIntegrals_eq_zero (f : L2)
    (hf :
      f ∈ (Submodule.span ℝ (Set.range normalizedSystem))ᗮ) :
    (∫ x in 0..1, f x = 0) ∧
      (∀ n : ℕ, ∫ x in 0..1, Real.cos (2 * Real.pi * (n + 1) * x) * f x = 0) ∧
      ∀ n : ℕ, ∫ x in 0..1, Real.sin (2 * Real.pi * (n + 1) * x) * f x = 0 := by
  -- first collapse orthogonality to plain real interval integrals before
  -- touching the complex Fourier coefficient formulas.
  have horth :=
    ((Submodule.span ℝ (Set.range normalizedSystem)).mem_orthogonal' f).1 hf
  have hsqrt2 : (Real.sqrt 2 : ℝ) ≠ 0 := by
    positivity
  have hconst : ∫ x in 0..1, f x = 0 := by
    -- The constant normalized mode is represented by the pointwise constant function `1`.
    have hconstInner : ⟪constant, f⟫_ℝ = 0 := by
      simpa [inner_eq_zero_symm, normalizedSystem] using
        horth _ (Submodule.subset_span ⟨Mode.constant, rfl⟩)
    rw [constant,
      inner_toLp_eq_intervalIntegral constantFun_memLp f] at hconstInner
    simpa [constantFun] using hconstInner
  refine ⟨hconst, ?_, ?_⟩
  · intro n
    -- The cosine branch differs from the plain cosine integral only by the factor `√2`.
    have hcosInner : ⟪cosine (n + 1), f⟫_ℝ = 0 := by
      simpa [inner_eq_zero_symm, normalizedSystem] using
        horth _ (Submodule.subset_span ⟨Mode.cosine n, rfl⟩)
    have hscaled :
        Real.sqrt 2 * ∫ x in 0..1, Real.cos (2 * Real.pi * (n + 1) * x) * f x = 0 := by
      rw [cosine,
        inner_toLp_eq_intervalIntegral (cosineFun_memLp (n + 1)) f] at hcosInner
      have hnormalized :
          ∫ x in 0..1, Real.sqrt 2 * (Real.cos (2 * Real.pi * (n + 1) * x) * f x) = 0 := by
        simpa [cosineFun, mul_assoc, mul_left_comm, mul_comm] using hcosInner
      rw [intervalIntegral.integral_const_mul] at hnormalized
      simpa [mul_assoc, mul_left_comm, mul_comm] using hnormalized
    exact (mul_eq_zero.mp hscaled).resolve_left hsqrt2
  · intro n
    -- The sine branch is handled in the same way after factoring out the normalization constant.
    have hsinInner : ⟪sine (n + 1), f⟫_ℝ = 0 := by
      simpa [inner_eq_zero_symm, normalizedSystem] using
        horth _ (Submodule.subset_span ⟨Mode.sine n, rfl⟩)
    have hscaled :
        Real.sqrt 2 * ∫ x in 0..1, Real.sin (2 * Real.pi * (n + 1) * x) * f x = 0 := by
      rw [sine,
        inner_toLp_eq_intervalIntegral (sineFun_memLp (n + 1)) f] at hsinInner
      have hnormalized :
          ∫ x in 0..1, Real.sqrt 2 * (Real.sin (2 * Real.pi * (n + 1) * x) * f x) = 0 := by
        simpa [sineFun, mul_assoc, mul_left_comm, mul_comm] using hsinInner
      rw [intervalIntegral.integral_const_mul] at hnormalized
      simpa [mul_assoc, mul_left_comm, mul_comm] using hnormalized
    exact (mul_eq_zero.mp hscaled).resolve_left hsqrt2

/-- The complexification of an `L²([0,1], λ)` function is square
integrable on `(0,1]`. -/
private lemma complexify_memLp_Ioc (f : L2) :
    MemLp (fun x ↦ (f x : ℂ)) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  -- Rewrite the interval measure from `Icc` to the `Ioc` form used by `fourierCoeffOn`.
  simpa [unitIntervalMeasure, restrict_Ioc_eq_restrict_Icc] using
    ((Lp.memLp f).ofReal : MemLp (fun x ↦ (f x : ℂ)) 2 unitIntervalMeasure)

/-- Multiplying the complexified function by a Fourier character keeps
it integrable on `(0,1]`. -/
private lemma fourierCharacterMul_complexify_integrable (f : L2) (n : ℤ) :
    Integrable (fun x : ℝ ↦ fourier n (x : AddCircle (1 : ℝ)) • (f x : ℂ))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  -- Fourier characters have pointwise norm `1`, so the product is dominated by the complexified
  -- representative itself on the finite interval measure.
  have hcomplex :
      Integrable (fun x ↦ (f x : ℂ)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    exact (complexify_memLp_Ioc f).integrable (by norm_num)
  refine Integrable.mono' hcomplex.norm
    ((((map_continuous (fourier n)).comp (AddCircle.continuous_mk' _)).aestronglyMeasurable).mul
      (complexify_memLp_Ioc f).aestronglyMeasurable) ?_
  filter_upwards [] with x
  have hfourier : ‖fourier n (x : AddCircle (1 : ℝ))‖ = 1 := by
    exact Circle.norm_coe (AddCircle.toCircle (n • (x : AddCircle (1 : ℝ))))
  rw [norm_smul, hfourier, one_mul]

/-- The exact integrand from `fourierCoeffOn_eq_integral` is
integrable on `(0,1]`. -/
private lemma fourierCoeffOnIntegrand_integrable (f : L2) (n : ℤ) :
    Integrable (fun x : ℝ ↦ fourier (-n) (x : AddCircle (1 : ℝ)) • (f x : ℂ))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  -- match the `fourierCoeffOn_eq_integral` normal form exactly once.
  simpa using fourierCharacterMul_complexify_integrable f (-n)

/-- The real part of a Fourier character times a real scalar keeps the
expected multiplicative shape. -/
private lemma fourierCharacterSmulOfReal_re (m : ℤ) (x r : ℝ) :
    RCLike.re (fourier m (x : AddCircle (1 : ℝ)) • (r : ℂ)) =
      RCLike.re (fourier m (x : AddCircle (1 : ℝ))) * r := by
  -- The real-valued factor contributes no imaginary part, so `simp` exposes plain multiplication.
  simp [smul_eq_mul]

/-- The imaginary part of a Fourier character times a real scalar keeps
the expected multiplicative shape. -/
private lemma fourierCharacterSmulOfReal_im (m : ℤ) (x r : ℝ) :
    RCLike.im (fourier m (x : AddCircle (1 : ℝ)) • (r : ℂ)) =
      RCLike.im (fourier m (x : AddCircle (1 : ℝ))) * r := by
  -- The real scalar kills the cross term in the imaginary-part formula.
  simp [smul_eq_mul]

/-- A positive Fourier coefficient of the complexified real function is
the complex number built from the cosine and sine interval integrals. -/
private lemma fourierCoeffOn_complexify_pos_eq (f : L2) (n : ℕ) :
    fourierCoeffOn zero_lt_one (fun x ↦ (f x : ℂ)) (Int.ofNat (n + 1)) =
      Complex.mk
        (∫ x in 0..1, Real.cos (2 * Real.pi * (n + 1) * x) * f x)
        (-(∫ x in 0..1, Real.sin (2 * Real.pi * (n + 1) * x) * f x)) := by
  -- rewrite the coefficient directly to the exact interval integrand, then
  -- read off the cosine and sine parts through `integral_re` and `integral_im`.
  have hInt := fourierCoeffOnIntegrand_integrable f (Int.ofNat (n + 1))
  have hcoeff :
      fourierCoeffOn zero_lt_one (fun x ↦ (f x : ℂ)) (Int.ofNat (n + 1)) =
        ∫ x in 0..1, fourier (-(Int.ofNat (n + 1))) (x : AddCircle (1 : ℝ)) • (f x : ℂ) := by
    -- The interval has length `1`, so the averaging factor disappears.
    rw [fourierCoeffOn_eq_integral (fun x ↦ (f x : ℂ)) (Int.ofNat (n + 1)) zero_lt_one]
    norm_num
  refine Complex.ext ?_ ?_
  · -- The real part is the cosine integral.
    rw [hcoeff]
    calc
      (∫ x in 0..1, fourier (-(Int.ofNat (n + 1))) (x : AddCircle (1 : ℝ)) • (f x : ℂ)).re
          = ∫ x in Set.Ioc (0 : ℝ) 1,
              RCLike.re (fourier (-(Int.ofNat (n + 1))) (x : AddCircle (1 : ℝ)) •
                (f x : ℂ)) ∂volume := by
                rw [intervalIntegral.integral_of_le zero_le_one]
                simpa using (integral_re hInt).symm
      _ = ∫ x in Set.Ioc (0 : ℝ) 1, Real.cos (2 * Real.pi * (n + 1) * x) * f x ∂volume := by
            refine integral_congr_ae ?_
            filter_upwards [] with x
            rw [fourierCharacterSmulOfReal_re, negativeFourierCharacter_re]
      _ = ∫ x in 0..1, Real.cos (2 * Real.pi * (n + 1) * x) * f x := by
            rw [intervalIntegral.integral_of_le zero_le_one]
  · -- The imaginary part is the negative sine integral.
    rw [hcoeff]
    calc
      (∫ x in 0..1, fourier (-(Int.ofNat (n + 1))) (x : AddCircle (1 : ℝ)) • (f x : ℂ)).im
          = ∫ x in Set.Ioc (0 : ℝ) 1,
              RCLike.im (fourier (-(Int.ofNat (n + 1))) (x : AddCircle (1 : ℝ)) •
                (f x : ℂ)) ∂volume := by
                rw [intervalIntegral.integral_of_le zero_le_one]
                simpa using (integral_im hInt).symm
      _ = ∫ x in Set.Ioc (0 : ℝ) 1, -(Real.sin (2 * Real.pi * (n + 1) * x) * f x) ∂volume := by
            refine integral_congr_ae ?_
            filter_upwards [] with x
            rw [fourierCharacterSmulOfReal_im, negativeFourierCharacter_im]
            ring
      _ = -(∫ x in Set.Ioc (0 : ℝ) 1, Real.sin (2 * Real.pi * (n + 1) * x) * f x ∂volume) := by
            rw [integral_neg]
      _ = -(∫ x in 0..1, Real.sin (2 * Real.pi * (n + 1) * x) * f x) := by
            rw [intervalIntegral.integral_of_le zero_le_one]

/-- A negative Fourier coefficient of the complexified real function is
the complex number built from the cosine and sine interval integrals with the positive sine sign. -/
private lemma fourierCoeffOn_complexify_neg_eq (f : L2) (n : ℕ) :
    fourierCoeffOn zero_lt_one (fun x ↦ (f x : ℂ)) (Int.negSucc n) =
      Complex.mk
        (∫ x in 0..1, Real.cos (2 * Real.pi * (n + 1) * x) * f x)
        (∫ x in 0..1, Real.sin (2 * Real.pi * (n + 1) * x) * f x) := by
  -- the negative frequency turns `fourier (-n)` into the positive character, so
  -- the sine term picks up the positive sign.
  have hInt := fourierCoeffOnIntegrand_integrable f (Int.negSucc n)
  have hcoeff :
      fourierCoeffOn zero_lt_one (fun x ↦ (f x : ℂ)) (Int.negSucc n) =
        ∫ x in 0..1, fourier (Int.ofNat (n + 1)) (x : AddCircle (1 : ℝ)) • (f x : ℂ) := by
    -- Again the interval length is `1`, so no averaging factor remains.
    rw [fourierCoeffOn_eq_integral (fun x ↦ (f x : ℂ)) (Int.negSucc n) zero_lt_one]
    norm_num
  refine Complex.ext ?_ ?_
  · -- The real part is the cosine integral.
    rw [hcoeff]
    calc
      (∫ x in 0..1, fourier (Int.ofNat (n + 1)) (x : AddCircle (1 : ℝ)) • (f x : ℂ)).re
          = ∫ x in Set.Ioc (0 : ℝ) 1,
              RCLike.re (fourier (Int.ofNat (n + 1)) (x : AddCircle (1 : ℝ)) •
                (f x : ℂ)) ∂volume := by
                rw [intervalIntegral.integral_of_le zero_le_one]
                simpa using (integral_re hInt).symm
      _ = ∫ x in Set.Ioc (0 : ℝ) 1, Real.cos (2 * Real.pi * (n + 1) * x) * f x ∂volume := by
            refine integral_congr_ae ?_
            filter_upwards [] with x
            rw [fourierCharacterSmulOfReal_re, positiveFourierCharacter_re]
      _ = ∫ x in 0..1, Real.cos (2 * Real.pi * (n + 1) * x) * f x := by
            rw [intervalIntegral.integral_of_le zero_le_one]
  · -- The imaginary part is now the positive sine integral.
    rw [hcoeff]
    calc
      (∫ x in 0..1, fourier (Int.ofNat (n + 1)) (x : AddCircle (1 : ℝ)) • (f x : ℂ)).im
          = ∫ x in Set.Ioc (0 : ℝ) 1,
              RCLike.im (fourier (Int.ofNat (n + 1)) (x : AddCircle (1 : ℝ)) •
                (f x : ℂ)) ∂volume := by
                rw [intervalIntegral.integral_of_le zero_le_one]
                simpa using (integral_im hInt).symm
      _ = ∫ x in Set.Ioc (0 : ℝ) 1, Real.sin (2 * Real.pi * (n + 1) * x) * f x ∂volume := by
            refine integral_congr_ae ?_
            filter_upwards [] with x
            rw [fourierCharacterSmulOfReal_im, positiveFourierCharacter_im]
      _ = ∫ x in 0..1, Real.sin (2 * Real.pi * (n + 1) * x) * f x := by
            rw [intervalIntegral.integral_of_le zero_le_one]

/-- The interval Fourier coefficients of the complexification of a
vector orthogonal to the normalized trigonometric span all vanish. -/
private lemma fourierCoeffOn_complexify_eq_zero_of_mem_orthogonal (f : L2)
    (hf :
      f ∈ (Submodule.span ℝ (Set.range normalizedSystem))ᗮ) :
    ∀ n : ℤ, fourierCoeffOn zero_lt_one (fun x ↦ (f x : ℂ)) n = 0 := by
  -- first extract the real interval vanishings, then read off each Fourier
  -- coefficient from the positive/negative branch formulas.
  have hintervals := orthogonalIntervalIntegrals_eq_zero f hf
  intro n
  cases n with
  | ofNat m =>
      cases m with
      | zero =>
          -- The zero-frequency coefficient is just the average of the function itself.
          change fourierCoeffOn zero_lt_one (fun x ↦ (f x : ℂ)) 0 = 0
          rw [fourierCoeffOn_eq_integral (fun x ↦ (f x : ℂ)) 0 zero_lt_one]
          norm_num
          calc
            ∫ x in 0..1, (f x : ℂ) = ((∫ x in 0..1, f x : ℝ) : ℂ) := by
              have hOfReal :
                  ∫ x in 0..1, ((fun x : ℝ ↦ f x) x : ℂ) =
                    ((∫ x in 0..1, (fun x : ℝ ↦ f x) x : ℝ) : ℂ) :=
                RCLike.intervalIntegral_ofReal
              simpa using hOfReal
            _ = 0 := by
              simpa using congrArg (fun t : ℝ ↦ (t : ℂ)) hintervals.1
      | succ k =>
          -- Positive frequencies vanish because both the cosine and sine integrals vanish.
          rw [fourierCoeffOn_complexify_pos_eq, hintervals.2.1 k, hintervals.2.2 k]
          apply Complex.ext <;> simp
  | negSucc k =>
      -- Negative frequencies use the analogous branch formula with the positive sine sign.
      rw [fourierCoeffOn_complexify_neg_eq, hintervals.2.1 k, hintervals.2.2 k]
      apply Complex.ext <;> simp

/-- The orthogonal complement of the normalized trigonometric span is
trivial. -/
private lemma normalizedFourierTrigonometricSystem_orthogonal_eq_bot :
    (Submodule.span ℝ (Set.range normalizedSystem))ᗮ = ⊥ := by
  -- once every complex Fourier coefficient vanishes, Parseval on `(0,1]`
  -- forces the square integral to vanish, hence the original `L²` class is zero.
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hcoeff := fourierCoeffOn_complexify_eq_zero_of_mem_orthogonal f hf
  have henergy :=
    tsum_sq_fourierCoeffOn zero_lt_one (complexify_memLp_Ioc f)
  -- All Fourier coefficients are zero, so Parseval collapses the square integral to zero.
  simp only [hcoeff, norm_zero, zero_pow two_ne_zero, tsum_zero, sub_zero, inv_one,
    one_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at henergy
  rw [intervalIntegral.integral_of_le zero_le_one] at henergy
  have hrealMemLpIoc : MemLp (fun x : ℝ ↦ f x) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    simpa [unitIntervalMeasure, restrict_Ioc_eq_restrict_Icc] using (Lp.memLp f)
  have hsqInt : Integrable (fun x : ℝ ↦ f x ^ 2) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    hrealMemLpIoc.integrable_sq
  have hnonneg :
      0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] fun x : ℝ ↦ f x ^ 2 := by
    -- Pointwise squares are nonnegative.
    filter_upwards [] with x
    positivity
  have hsqAeZero :
      (fun x : ℝ ↦ f x ^ 2) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] 0 := by
    -- Zero integral of a nonnegative function forces almost-everywhere vanishing.
    exact (integral_eq_zero_iff_of_nonneg_ae hnonneg hsqInt).1 henergy.symm
  have hrealAeZeroIoc : (fun x : ℝ ↦ f x) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] 0 := by
    -- Pointwise, a real square is zero exactly when the original value is zero.
    filter_upwards [hsqAeZero] with x hx
    exact eq_zero_of_pow_eq_zero hx
  have hrealAeZero : (fun x : ℝ ↦ f x) =ᵐ[unitIntervalMeasure] 0 := by
    -- Convert the `(0,1]` statement back to the interval measure `[0,1]`.
    simpa [unitIntervalMeasure, restrict_Ioc_eq_restrict_Icc] using hrealAeZeroIoc
  exact Lp.eq_zero_iff_ae_eq_zero.mpr hrealAeZero

-- Proof sketch: the closed linear span of the normalized trigonometric system contains the image
-- of all trigonometric polynomials, which are dense in `L²([0,1], λ)`.
/-- The normalized trigonometric system spans `L²([0,1], λ)` densely. -/
theorem normalizedSystem_dense_span :
    (Submodule.span ℝ (Set.range normalizedSystem)).topologicalClosure = ⊤ :=
  by
  -- Rewrite dense spanning as trivial orthogonal complement and reuse the previous lemma.
  rw [Submodule.topologicalClosure_eq_top_iff]
  exact normalizedFourierTrigonometricSystem_orthogonal_eq_bot

/-- The Hilbert basis for the normalized real trigonometric system on `[0,1]`. -/
def basis : HilbertBasis Mode ℝ L2 :=
  HilbertBasis.mk normalizedSystem_orthonormal
    (le_of_eq normalizedSystem_dense_span.symm)

/-- The real Fourier Hilbert basis evaluates to the normalized trigonometric modes. -/
@[simp] theorem coe_basis :
    ⇑basis = normalizedSystem := by
  simp [basis]

/-- The Hilbert-basis Fourier coefficient of `f` is the inner product with the
corresponding normalized trigonometric mode. -/
theorem basis_repr_apply
    (f : L2) (i : Mode) :
    basis.repr f i = ⟪normalizedSystem i, f⟫_ℝ := by
  simpa [basis] using
    HilbertBasis.repr_apply_apply basis f i

/-- The normalized trigonometric expansion of an `L²([0,1], λ)` function converges to
that function in the Hilbert-space sense. -/
theorem hasSum_normalizedExpansion (f : L2) :
    HasSum
      (fun i : Mode ↦
        basis.repr f i • normalizedSystem i)
      f := by
  simpa [basis] using HilbertBasis.hasSum_repr basis f

/-- The positive-frequency sine modes are the sine branch of the
normalized Fourier basis. -/
theorem sine_succ_orthonormal :
    Orthonormal ℝ (fun n : ℕ ↦ sine (n + 1)) := by
  -- Restricting the normalized trigonometric system to its sine branch preserves orthonormality.
  change Orthonormal ℝ (normalizedSystem ∘ Mode.sine)
  exact normalizedSystem_orthonormal.comp Mode.sine (fun ⦃_ _⦄ h ↦ Mode.sine.inj h)

/-- The positive-frequency cosine modes are the cosine branch of the
normalized Fourier basis. -/
theorem cosine_succ_orthonormal :
    Orthonormal ℝ (fun n : ℕ ↦ cosine (n + 1)) := by
  -- Restricting the normalized trigonometric system to its cosine branch preserves orthonormality.
  change Orthonormal ℝ (normalizedSystem ∘ Mode.cosine)
  exact normalizedSystem_orthonormal.comp Mode.cosine (fun ⦃_ _⦄ h ↦ Mode.cosine.inj h)

/-- The functions `C₀, Sₙ, Cₙ` with `n ∈ ℕ+` form an orthogonal system in
`L²([0,1], λ)`. -/
theorem trigonometricSystem_pairwise_orthogonal :
    Pairwise fun i j : Mode ↦
      ⟪trigonometricSystem i, trigonometricSystem j⟫_ℝ = 0 :=
  by
  intro i j hij
  -- The nonconstant modes already belong to the normalized orthonormal family.
  have horth := normalizedSystem_orthonormal
  cases i with
  | constant =>
      cases j with
      | constant =>
          exact (hij rfl).elim
      | sine n =>
          -- only the constant mode differs from the normalized family, by a scalar.
          have hzero : ⟪constant, sine (n + 1)⟫_ℝ = 0 := by
            simpa [normalizedSystem] using
              horth.inner_eq_zero
                (show Mode.constant ≠ Mode.sine n by simp)
          calc
            ⟪trigonometricSystem .constant, trigonometricSystem (.sine n)⟫_ℝ
                = ⟪Real.sqrt 2 • constant, sine (n + 1)⟫_ℝ := by
                    simp [trigonometricSystem, cosine_zero_eq_smul_constant]
            _ = Real.sqrt 2 * ⟪constant, sine (n + 1)⟫_ℝ := by
                  rw [real_inner_smul_left]
            _ = 0 := by simp [hzero]
      | cosine n =>
          have hzero : ⟪constant, cosine (n + 1)⟫_ℝ = 0 := by
            simpa [normalizedSystem] using
              horth.inner_eq_zero
                (show Mode.constant ≠ Mode.cosine n by simp)
          calc
            ⟪trigonometricSystem .constant, trigonometricSystem (.cosine n)⟫_ℝ
                = ⟪Real.sqrt 2 • constant, cosine (n + 1)⟫_ℝ := by
                    simp [trigonometricSystem, cosine_zero_eq_smul_constant]
            _ = Real.sqrt 2 * ⟪constant, cosine (n + 1)⟫_ℝ := by
                  rw [real_inner_smul_left]
            _ = 0 := by simp [hzero]
  | sine m =>
      cases j with
      | constant =>
          have hzero : ⟪sine (m + 1), constant⟫_ℝ = 0 := by
            simpa [normalizedSystem] using
              horth.inner_eq_zero
                (show Mode.sine m ≠ Mode.constant by simp)
          calc
            ⟪trigonometricSystem (.sine m), trigonometricSystem .constant⟫_ℝ
                = ⟪sine (m + 1), Real.sqrt 2 • constant⟫_ℝ := by
                    simp [trigonometricSystem, cosine_zero_eq_smul_constant]
            _ = Real.sqrt 2 * ⟪sine (m + 1), constant⟫_ℝ := by
                  rw [real_inner_smul_right]
            _ = 0 := by simp [hzero]
      | sine n =>
          simpa [trigonometricSystem, normalizedSystem] using
            horth.inner_eq_zero
              (show Mode.sine m ≠ Mode.sine n from hij)
      | cosine n =>
          simpa [trigonometricSystem, normalizedSystem] using
            horth.inner_eq_zero
              (show Mode.sine m ≠ Mode.cosine n by simp)
  | cosine m =>
      cases j with
      | constant =>
          have hzero : ⟪cosine (m + 1), constant⟫_ℝ = 0 := by
            simpa [normalizedSystem] using
              horth.inner_eq_zero
                (show Mode.cosine m ≠ Mode.constant by simp)
          calc
            ⟪trigonometricSystem (.cosine m), trigonometricSystem .constant⟫_ℝ
                = ⟪cosine (m + 1), Real.sqrt 2 • constant⟫_ℝ := by
                    simp [trigonometricSystem, cosine_zero_eq_smul_constant]
            _ = Real.sqrt 2 * ⟪cosine (m + 1), constant⟫_ℝ := by
                  rw [real_inner_smul_right]
            _ = 0 := by simp [hzero]
      | sine n =>
          simpa [trigonometricSystem, normalizedSystem] using
            horth.inner_eq_zero
              (show Mode.cosine m ≠ Mode.sine n by simp)
      | cosine n =>
          simpa [trigonometricSystem, normalizedSystem] using
            horth.inner_eq_zero
              (show Mode.cosine m ≠ Mode.cosine n from hij)

end

end RealFourier
