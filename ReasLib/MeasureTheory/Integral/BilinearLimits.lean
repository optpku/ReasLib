/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Integral.Bilinear
public import ReasLib.MeasureTheory.Function.LpConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Limits of integrated bilinear pairings

Strong L² convergence in both arguments suffices for convergence on any
subinterval. Only measurability of the evaluations of the bilinear field is required.
-/

public section

open Filter Set
open scoped Topology Interval ENNReal

namespace MeasureTheory.TendstoInLp

section Bilinear

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem integral_bilinear_field {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {u : ℕ → P → X} {v : ℕ → P → Y} {f : P → X} {g : P → Y}
    (hu : TendstoInLp 2 μ u f) (hv : TendstoInLp 2 μ v g)
    (B : P → X →L[ℝ] Y →L[ℝ] Z) (hB : ∀ x y, AEStronglyMeasurable (fun t => B t x y) μ)
    {C : ℝ} (hC : ∀ᵐ t ∂μ, ‖B t‖ ≤ C) :
    Tendsto (fun n => ∫ t, B t (u n t) (v n t) ∂μ) atTop (𝓝 (∫ t, B t (f t) (g t) ∂μ)) := by
  have he {x : P → X} {y : P → Y} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) :
      Lp.integralBilinear B hB hC (hx.toLp x) (hy.toLp y) = ∫ t, B t (x t) (y t) ∂μ := by
    rw [Lp.integralBilinear_apply]
    apply integral_congr_ae
    filter_upwards [hx.coeFn_toLp, hy.coeFn_toLp] with t ht ht'
    rw [ht, ht']
  have hc : Continuous (fun z : Lp X 2 μ × Lp Y 2 μ => Lp.integralBilinear B hB hC z.1 z.2) :=
    ((Lp.integralBilinear B hB hC).continuous.comp continuous_fst).clm_apply continuous_snd
  simpa only [Function.comp_def, he] using
    (hc.tendsto _).comp (hu.tendsto_toLp.prodMk_nhds hv.tendsto_toLp)

/-- A fixed pairing works with any conjugate exponents, including 1 and ∞. -/
theorem intervalIntegral_bilinear {μ ν : Measure ℝ} {a b : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] [CompleteSpace Z]
    {u : ℕ → ℝ → X} {v : ℕ → ℝ → Y} {f : ℝ → X} {g : ℝ → Y}
    (hu : TendstoInLp p μ u f) (hv : TendstoInLp q μ v g)
    (h : ν.restrict (Ι a b) ≤ μ) (B : X →L[ℝ] Y →L[ℝ] Z) :
    Tendsto (fun n => ∫ t in a..b, B (u n t) (v n t) ∂ν) atTop
      (𝓝 (∫ t in a..b, B (f t) (g t) ∂ν)) := by
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact ((hu.mono_measure h).integral_bilinear (hv.mono_measure h) B).const_smul _

end Bilinear

theorem intervalIntegral_inner {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {μ ν : Measure ℝ} {a b : ℝ} {u v : ℕ → ℝ → X} {f g : ℝ → X}
    (hu : TendstoInLp 2 μ u f) (hv : TendstoInLp 2 μ v g) (h : ν.restrict (Ι a b) ≤ μ) :
    Tendsto (fun n => ∫ t in a..b, inner ℝ (u n t) (v n t) ∂ν) atTop
      (𝓝 (∫ t in a..b, inner ℝ (f t) (g t) ∂ν)) :=
  hu.intervalIntegral_bilinear hv h (innerSL ℝ)

end MeasureTheory.TendstoInLp
