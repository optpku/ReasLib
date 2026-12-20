/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.WithDensity
import ReasLib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Marginal and conditional laws from joint densities

For a pair of real random variables with a joint Lebesgue density, integrating
out the second coordinate gives the first marginal density. Dividing the joint
density by that marginal density gives the regular conditional density of the
second variable given the first, almost everywhere under the first marginal law.
Conditioning in the other direction gives a ratio of integrals for the conditional
expectation of an integrable transform of the first variable.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 8.
-/

public section

open MeasureTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The `x`-marginal density obtained by integrating a joint density on `ℝ × ℝ` over the second
coordinate. -/
@[expose] noncomputable def fstMarginalDensity (f : ℝ → ℝ → ℝ≥0∞) : ℝ → ℝ≥0∞ :=
  fun x ↦ ∫⁻ y, f x y ∂(volume : Measure ℝ)

/-- The first marginal density of a measurable joint density is
measurable. -/
private theorem measurable_fstMarginalDensity
    {f : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable fun z : ℝ × ℝ ↦ f z.1 z.2) :
    Measurable (fstMarginalDensity f) := by
  -- Proof comment: this is the standard measurability of the fiberwise Tonelli integral.
  exact Measurable.lintegral_prod_right (ν := (volume : Measure ℝ)) (f := f) hf

variable (P : Measure Ω)
variable {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ≥0∞}
-- Proof sketch: rewrite the joint law of `(X, Y)` as the density measure on `ℝ × ℝ`, then push
-- forward along `Prod.fst` and use Fubini/product-measure identities to identify the resulting
-- marginal with `volume.withDensity (fstMarginalDensity f)`.
/-- The first marginal of a joint Lebesgue density is obtained by integrating out the second
coordinate. -/
theorem hasLaw_fst_of_jointDensity
    (hf : Measurable fun z : ℝ × ℝ ↦ f z.1 z.2)
    (hXY_law : HasLaw (fun ω ↦ (X ω, Y ω))
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
        fun z : ℝ × ℝ ↦ f z.1 z.2) P)
    :
    HasLaw X ((volume : Measure ℝ).withDensity (fstMarginalDensity f)) P := by
  have hfst_law : HasLaw Prod.fst ((volume : Measure ℝ).withDensity (fstMarginalDensity f))
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
        fun z : ℝ × ℝ ↦ f z.1 z.2) :=
    ⟨measurable_fst.aemeasurable, Measure.map_fst_prod_withDensity volume volume hf⟩
  exact hfst_law.comp hXY_law

-- Proof sketch: use the previous marginal-law statement to replace `P.map X` by
-- `volume.withDensity (fstMarginalDensity f)`, then show that the set where
-- `fstMarginalDensity f = 0` has zero mass for this density measure.
/-- Under the marginal law determined by a joint density, the marginal density is positive for
`P.map X`-almost every `x`. -/
theorem fstMarginalDensity_pos_ae_of_jointDensity
    (hf : Measurable fun z : ℝ × ℝ ↦ f z.1 z.2)
    (hXY_law : HasLaw (fun ω ↦ (X ω, Y ω))
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
        fun z : ℝ × ℝ ↦ f z.1 z.2) P)
    :
    ∀ᵐ x ∂P.map X, 0 < fstMarginalDensity f x := by
  have hX_law := hasLaw_fst_of_jointDensity (P := P) (X := X) (Y := Y) (f := f)
    hf hXY_law
  -- Proof comment: under the `withDensity` marginal law, only points with nonzero marginal
  -- density contribute.
  rw [hX_law.map_eq, ae_withDensity_iff (measurable_fstMarginalDensity (f := f) hf)]
  exact Filter.Eventually.of_forall fun x hx ↦ bot_lt_iff_ne_bot.mpr hx

/-- If the first marginal density vanishes at `x`, then the whole fiber
`y ↦ f x y` vanishes `volume`-almost everywhere. -/
private theorem fiber_ae_eq_zero_of_fstMarginalDensity_eq_zero
    {f : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable fun z : ℝ × ℝ ↦ f z.1 z.2)
    {x : ℝ} (hx : fstMarginalDensity f x = 0) :
    (fun y : ℝ ↦ f x y) =ᵐ[(volume : Measure ℝ)] 0 := by
  have hfiber_meas : Measurable fun y : ℝ ↦ f x y := Measurable.of_uncurry_left hf
  -- Proof comment: the fiber integral defining the marginal is zero, so the nonnegative fiber
  -- function itself is zero almost everywhere.
  exact (lintegral_eq_zero_iff hfiber_meas).mp (by simpa [fstMarginalDensity] using hx)

/-- Away from points where the marginal density is infinite, multiplying
the normalized fiber kernel by the marginal density recovers the original fiber mass on every
measurable set. -/
private theorem fstMarginalDensity_mul_densityRatio_apply_of_ne_top
    {f : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable fun z : ℝ × ℝ ↦ f z.1 z.2)
    {t : Set ℝ} (ht : MeasurableSet t) {x : ℝ}
    (hx_top : fstMarginalDensity f x ≠ ∞) :
    fstMarginalDensity f x *
        Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
          (fun x y ↦ f x y / fstMarginalDensity f x) x t
      =
        ∫⁻ y in t, f x y ∂(volume : Measure ℝ) := by
  have hfm_meas := measurable_fstMarginalDensity (f := f) hf
  have hratio_meas :
      Measurable (Function.uncurry fun x y ↦ f x y / fstMarginalDensity f x) := by
    exact hf.div (hfm_meas.comp measurable_fst)
  have hfiber_meas : Measurable fun y : ℝ ↦ f x y := Measurable.of_uncurry_left hf
  -- Proof comment: evaluate the `withDensity` kernel on `t` and split on whether the marginal
  -- density vanishes. If it does not vanish, finite cancellation gives the identity.
  rw [Kernel.withDensity_apply' (Kernel.const ℝ (volume : Measure ℝ)) hratio_meas x t,
    Kernel.const_apply]
  by_cases hx_zero : fstMarginalDensity f x = 0
  · have hzero_ae := fiber_ae_eq_zero_of_fstMarginalDensity_eq_zero hf hx_zero
    have hfiber_zero : ∫⁻ y in t, f x y ∂(volume : Measure ℝ) = 0 :=
      (setLIntegral_eq_zero_iff ht hfiber_meas).2 (hzero_ae.mono fun _ hy _ ↦ hy)
    simp [hx_zero, hfiber_zero]
  · rw [show (fun y : ℝ ↦ f x y / fstMarginalDensity f x) =
      fun y ↦ f x y * (fstMarginalDensity f x)⁻¹ by
        funext y
        rw [div_eq_mul_inv]]
    rw [lintegral_mul_const (fstMarginalDensity f x)⁻¹ hfiber_meas]
    calc
      fstMarginalDensity f x *
          ((∫⁻ y in t, f x y ∂(volume : Measure ℝ)) *
            (fstMarginalDensity f x)⁻¹)
        = (∫⁻ y in t, f x y ∂(volume : Measure ℝ)) *
            (fstMarginalDensity f x * (fstMarginalDensity f x)⁻¹) := by
              ac_rfl
      _ = (∫⁻ y in t, f x y ∂(volume : Measure ℝ)) * 1 := by
            rw [ENNReal.mul_inv_cancel hx_zero hx_top]
      _ = ∫⁻ y in t, f x y ∂(volume : Measure ℝ) := by simp

/-- The raw density-ratio kernel has total mass at most `1` on every
fiber, so it is a finite kernel. -/
private theorem densityRatioKernel_univ_le_one
    {f : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable fun z : ℝ × ℝ ↦ f z.1 z.2) :
    ∀ x : ℝ,
      Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
          (fun x y ↦ f x y / fstMarginalDensity f x) x Set.univ ≤ 1 := by
  have hratio_meas :
      Measurable (Function.uncurry fun x y ↦ f x y / fstMarginalDensity f x) := by
    exact
      hf.div ((measurable_fstMarginalDensity (f := f) hf).comp measurable_fst)
  intro x
  by_cases hx_zero : fstMarginalDensity f x = 0
  · -- Proof comment: if the marginal mass is zero, the whole fiber density vanishes a.e., so the
    -- corresponding `withDensity` kernel is the zero measure.
    rw [Kernel.withDensity_apply' (Kernel.const ℝ (volume : Measure ℝ)) hratio_meas x Set.univ,
      Kernel.const_apply]
    have hzero_ae :=
      fiber_ae_eq_zero_of_fstMarginalDensity_eq_zero (f := f) hf hx_zero
    have hratio_zero :
        (fun y : ℝ ↦ f x y / fstMarginalDensity f x) =ᵐ[(volume : Measure ℝ)] 0 := by
      filter_upwards [hzero_ae] with y hy
      simp [hx_zero, hy]
    have hratio_zero_integral :
        ∫⁻ b in Set.univ, f x b / fstMarginalDensity f x ∂(volume : Measure ℝ) = 0 := by
      have hplain :
          ∫⁻ b, f x b / fstMarginalDensity f x ∂(volume : Measure ℝ) = 0 := by
        rw [lintegral_congr_ae hratio_zero]
        simp
      simpa [Measure.restrict_univ] using hplain
    rw [hratio_zero_integral]
    simp
  · by_cases hx_top : fstMarginalDensity f x = ∞
    · -- Proof comment: division by an infinite marginal density kills the fiber density pointwise.
      rw [Kernel.withDensity_apply' (Kernel.const ℝ (volume : Measure ℝ)) hratio_meas x Set.univ,
        Kernel.const_apply]
      simp [hx_top]
    · -- Proof comment: on a finite nonzero fiber, the normalized density integrates to `1`.
      have hmass :
          fstMarginalDensity f x *
              Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
                (fun x y ↦ f x y / fstMarginalDensity f x) x Set.univ
            = fstMarginalDensity f x := by
        simpa [fstMarginalDensity] using
          fstMarginalDensity_mul_densityRatio_apply_of_ne_top
            (f := f) hf MeasurableSet.univ (x := x) hx_top
      have hunit :
          Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
              (fun x y ↦ f x y / fstMarginalDensity f x) x Set.univ
            = 1 := by
        calc
          Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
              (fun x y ↦ f x y / fstMarginalDensity f x) x Set.univ
            = (fstMarginalDensity f x)⁻¹ *
                (fstMarginalDensity f x *
                  Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
                    (fun x y ↦ f x y / fstMarginalDensity f x) x Set.univ) := by
                symm
                simpa [mul_assoc] using
                  (ENNReal.inv_mul_cancel_left
                    (a := fstMarginalDensity f x)
                    (b := Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
                      (fun x y ↦ f x y / fstMarginalDensity f x) x Set.univ)
                    hx_zero hx_top)
          _ = (fstMarginalDensity f x)⁻¹ * fstMarginalDensity f x := by rw [hmass]
          _ = 1 := by simpa [hx_zero, hx_top] using
                (ENNReal.inv_mul_cancel hx_zero hx_top)
      simp [hunit]

/-- For a joint probability law with Lebesgue density, the joint density factors
`volume.prod volume`-almost everywhere as the first marginal density times the normalized fiber
density. -/
private theorem jointDensity_ae_eq_fstMarginalDensity_mul_ratio
    (P : Measure Ω)
    [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable fun z : ℝ × ℝ ↦ f z.1 z.2)
    (hXY_law : HasLaw (fun ω ↦ (X ω, Y ω))
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
        fun z : ℝ × ℝ ↦ f z.1 z.2) P) :
    (fun z : ℝ × ℝ ↦ f z.1 z.2) =ᵐ[((volume : Measure ℝ).prod (volume : Measure ℝ))]
      (fun z ↦
        fstMarginalDensity f z.1 * (f z.1 z.2 / fstMarginalDensity f z.1)) := by
  have hfm_meas : Measurable (fstMarginalDensity f) :=
    measurable_fstMarginalDensity (f := f) hf
  have hratio_meas :
      Measurable (fun z : ℝ × ℝ ↦ f z.1 z.2 / fstMarginalDensity f z.1) := by
    exact hf.div (hfm_meas.comp measurable_fst)
  have hfactor_meas :
      Measurable (fun z : ℝ × ℝ ↦
        fstMarginalDensity f z.1 * (f z.1 z.2 / fstMarginalDensity f z.1)) := by
    exact (hfm_meas.comp measurable_fst).mul hratio_meas
  have hX_law := hasLaw_fst_of_jointDensity (P := P) (X := X) (Y := Y) (f := f)
    hf hXY_law
  have hfm_ne_top : ∫⁻ x, fstMarginalDensity f x ∂(volume : Measure ℝ) ≠ ∞ := by
    have hfm_univ :
        ((volume : Measure ℝ).withDensity (fstMarginalDensity f)) Set.univ ≠ ∞ := by
      rw [← hX_law.map_eq]
      exact measure_ne_top (P.map X) Set.univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hfm_univ
  have hfm_ae_lt_top :
      ∀ᵐ x ∂(volume : Measure ℝ), fstMarginalDensity f x < ∞ :=
    ae_lt_top hfm_meas hfm_ne_top
  have hfiber_factor :
      ∀ᵐ x ∂(volume : Measure ℝ),
        ∀ᵐ y ∂(volume : Measure ℝ),
          f x y =
            fstMarginalDensity f x * (f x y / fstMarginalDensity f x) := by
    filter_upwards [hfm_ae_lt_top] with x hx_top
    by_cases hx_zero : fstMarginalDensity f x = 0
    · have hzero_ae :=
        fiber_ae_eq_zero_of_fstMarginalDensity_eq_zero (f := f) hf hx_zero
      filter_upwards [hzero_ae] with y hy
      simp [hx_zero, hy]
    · -- Proof comment: outside the zero-marginal exceptional set, ENNReal cancellation gives the
      -- fiberwise factorization pointwise for every `y`.
      exact Filter.Eventually.of_forall fun y ↦ by
        symm
        exact ENNReal.mul_div_cancel hx_zero hx_top.ne
  -- Proof comment: upgrade the fiberwise a.e. factorization to the product measure.
  change ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),
    f z.1 z.2 =
      fstMarginalDensity f z.1 * (f z.1 z.2 / fstMarginalDensity f z.1)
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf hfactor_meas)]
  simpa using hfiber_factor

/-- The joint law equals the composition-product of the `X`-marginal and
the raw density-ratio kernel. -/
private theorem map_pair_eq_compProd_densityRatio
    (P : Measure Ω)
    [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable fun z : ℝ × ℝ ↦ f z.1 z.2)
    (hXY_law : HasLaw (fun ω ↦ (X ω, Y ω))
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
        fun z : ℝ × ℝ ↦ f z.1 z.2) P) :
    P.map (fun ω ↦ (X ω, Y ω)) = P.map X ⊗ₘ
      Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
        (fun x y ↦ f x y / fstMarginalDensity f x) := by
  let κ : Kernel ℝ ℝ :=
    Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
      (fun x y ↦ f x y / fstMarginalDensity f x)
  have hfm_meas : Measurable (fstMarginalDensity f) :=
    measurable_fstMarginalDensity (f := f) hf
  have hratio_meas :
      Measurable (Function.uncurry fun x y ↦ f x y / fstMarginalDensity f x) := by
    exact hf.div (hfm_meas.comp measurable_fst)
  have hκfinite : IsFiniteKernel κ := by
    refine ⟨⟨1, by simp, fun x ↦ ?_⟩⟩
    simpa [κ] using densityRatioKernel_univ_le_one (f := f) hf x
  letI : IsSFiniteKernel
      (Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
        (fun x y ↦ f x y / fstMarginalDensity f x)) :=
    Kernel.IsFiniteKernel.isSFiniteKernel (h := hκfinite)
  have hfactor_ae :=
    jointDensity_ae_eq_fstMarginalDensity_mul_ratio
      (P := P) (X := X) (Y := Y) (f := f) hf hXY_law
  have hX_law := hasLaw_fst_of_jointDensity (P := P) (X := X) (Y := Y) (f := f)
    hf hXY_law
  -- Route correction: normalize both sides to the same `withDensity` shape before invoking the
  -- composition-product rewrite lemmas.
  calc
    P.map (fun ω ↦ (X ω, Y ω))
        = (((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
            fun z : ℝ × ℝ ↦ f z.1 z.2) := by
            rw [hXY_law.map_eq]
    _ = (((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
          fun z : ℝ × ℝ ↦
            fstMarginalDensity f z.1 * (f z.1 z.2 / fstMarginalDensity f z.1)) := by
          simpa using MeasureTheory.withDensity_congr_ae hfactor_ae
    _ = (((volume : Measure ℝ).withDensity (fstMarginalDensity f)).prod
          (volume : Measure ℝ)).withDensity
            (fun z : ℝ × ℝ ↦ f z.1 z.2 / fstMarginalDensity f z.1) := by
          calc
            (((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
                fun z : ℝ × ℝ ↦
                  fstMarginalDensity f z.1 * (f z.1 z.2 / fstMarginalDensity f z.1))
              = ((((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
                    fun z : ℝ × ℝ ↦ fstMarginalDensity f z.1)).withDensity
                  (fun z : ℝ × ℝ ↦ f z.1 z.2 / fstMarginalDensity f z.1) := by
                    exact MeasureTheory.withDensity_mul
                      ((volume : Measure ℝ).prod (volume : Measure ℝ))
                      (f := fun z : ℝ × ℝ ↦ fstMarginalDensity f z.1)
                      (g := fun z : ℝ × ℝ ↦ f z.1 z.2 / fstMarginalDensity f z.1)
                      (hfm_meas.comp measurable_fst) hratio_meas
            _ = (((volume : Measure ℝ).withDensity (fstMarginalDensity f)).prod
                  (volume : Measure ℝ)).withDensity
                    (fun z : ℝ × ℝ ↦ f z.1 z.2 / fstMarginalDensity f z.1) := by
                  rw [← MeasureTheory.prod_withDensity_left (μ := (volume : Measure ℝ))
                    (ν := (volume : Measure ℝ)) (f := fstMarginalDensity f) hfm_meas]
    _ = ((P.map X).prod (volume : Measure ℝ)).withDensity
          (fun z : ℝ × ℝ ↦ f z.1 z.2 / fstMarginalDensity f z.1) := by
          rw [← hX_law.map_eq]
    _ = P.map X ⊗ₘ κ := by
          rw [← Measure.compProd_const (μ := P.map X) (ν := (volume : Measure ℝ))]
          exact (Measure.compProd_withDensity (μ := P.map X)
            (κ := Kernel.const ℝ (volume : Measure ℝ))
            (g := fun x y ↦ f x y / fstMarginalDensity f x) hratio_meas).symm

variable [IsProbabilityMeasure P]

-- Proof sketch: first identify the law of `(X, Y)` with the density measure
-- `((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity (fun z ↦ f z.1 z.2)`. Then apply
-- `condDistrib_ae_eq_of_measure_eq_compProd` to the canonical candidate kernel
-- `Kernel.withDensity (Kernel.const ℝ volume) (fun x y ↦ f x y / fstMarginalDensity f x)`,
-- using Fubini to show that its composition-product with `P.map X` recovers the joint law. The
-- previous positivity statement identifies the normalizing marginal factor on `P.map X`-almost
-- every `x`.
/-- If `(X, Y)` has joint Lebesgue density `f`, then the regular conditional
distribution kernel of `Y` given `X` is, for `P.map X`-almost every `x`, the Lebesgue-density
kernel with density `y ↦ f x y / fstMarginalDensity f x`. -/
theorem condDistrib_ae_eq_densityRatio
    (hf : Measurable fun z : ℝ × ℝ ↦ f z.1 z.2)
    (hXY_law : HasLaw (fun ω ↦ (X ω, Y ω))
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
        fun z : ℝ × ℝ ↦ f z.1 z.2) P) :
    condDistrib Y X P =ᵐ[P.map X]
      Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
        (fun x y ↦ f x y / fstMarginalDensity f x) := by
  let κ : Kernel ℝ ℝ :=
    Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
      (fun x y ↦ f x y / fstMarginalDensity f x)
  have hκfinite : IsFiniteKernel κ := by
    refine ⟨⟨1, by simp, fun x ↦ ?_⟩⟩
    simpa [κ] using densityRatioKernel_univ_le_one (f := f) hf x
  have hpair :=
    map_pair_eq_compProd_densityRatio
      (P := P) (X := X) (Y := Y) (f := f) hf hXY_law
  have hX_meas : AEMeasurable X P :=
    measurable_fst.aemeasurable.comp_aemeasurable hXY_law.aemeasurable
  have hY_meas : AEMeasurable Y P := by
    exact measurable_snd.aemeasurable.comp_aemeasurable hXY_law.aemeasurable
  -- Proof comment: once the joint law is written as a composition-product, the a.e. uniqueness
  -- theorem for `condDistrib` identifies the conditional kernel with the density-ratio kernel.
  letI : IsFiniteKernel κ := hκfinite
  exact condDistrib_ae_eq_of_measure_eq_compProd (κ := κ) hX_meas hY_meas hpair

-- Proof sketch: apply the kernel-valued conditional-density statement above and evaluate both
-- sides on `s` using `Kernel.withDensity_apply'`.
/-- For every measurable `s`, the conditional probability of `Y ∈ s` given `X = x` is the
integral of the conditional density over `s`, for `P.map X`-almost every `x`. -/
theorem condDistrib_apply_ae_eq_lintegral_densityRatio
    (hf : Measurable fun z : ℝ × ℝ ↦ f z.1 z.2)
    (hXY_law : HasLaw (fun ω ↦ (X ω, Y ω))
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
        fun z : ℝ × ℝ ↦ f z.1 z.2) P)
    {s : Set ℝ} (_hs : MeasurableSet s) :
    (fun x ↦ condDistrib Y X P x s) =ᵐ[P.map X]
      fun x ↦ ∫⁻ y in s, f x y / fstMarginalDensity f x ∂(volume : Measure ℝ) := by
  have hratio_meas :
      Measurable (Function.uncurry fun x y ↦ f x y / fstMarginalDensity f x) := by
    exact
      hf.div ((measurable_fstMarginalDensity (f := f) hf).comp measurable_fst)
  -- Proof comment: evaluate the kernel identity from the previous theorem on the measurable set
  -- `s`.
  filter_upwards [condDistrib_ae_eq_densityRatio
    (P := P) (X := X) (Y := Y) (f := f) hf hXY_law] with x hx
  rw [hx, Kernel.withDensity_apply' (Kernel.const ℝ (volume : Measure ℝ)) hratio_meas x s,
    Kernel.const_apply]

/-- Swapping the coordinates of a joint Lebesgue density pushes forward its measure
to the measure with the swapped density. -/
private lemma map_swap_withDensity_jointDensity {f : ℝ → ℝ → ENNReal}
    (hf : Measurable fun z : ℝ × ℝ ↦ f z.1 z.2) :
    ((((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
        fun z : ℝ × ℝ ↦ f z.1 z.2)).map Prod.swap
      = (((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
          fun z : ℝ × ℝ ↦ f z.2 z.1) := by
  have hswap : MeasurePreserving
      (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  exact hswap.map_withDensity_equiv _ hf

/-- Integrating against the flipped density-ratio kernel gives the quotient of the two
real Lebesgue integrals when the marginal density is finite and positive. -/
private lemma integralCondKernelEqJointDensityRatio
    {f : ℝ → ℝ → ENNReal} (h : ℝ → ℝ)
    (hf : Measurable fun z : ℝ × ℝ ↦ f z.1 z.2) {y : ℝ}
    (hy_pos : 0 < fstMarginalDensity (fun y x ↦ f x y) y)
    (hy_top : fstMarginalDensity (fun y x ↦ f x y) y < ⊤) :
    ∫ x, h x ∂(Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
        (fun y x ↦ f x y / fstMarginalDensity (fun y x ↦ f x y) y) y)
      = (∫ x, h x * (f x y).toReal) / (∫ x, (f x y).toReal) := by
  let d : ℝ≥0∞ := fstMarginalDensity (fun y x ↦ f x y) y
  have hf_flip : Measurable fun z : ℝ × ℝ ↦ f z.2 z.1 := hf.comp measurable_swap
  have hd_meas : Measurable (fun y : ℝ ↦ fstMarginalDensity (fun y x ↦ f x y) y) :=
    measurable_fstMarginalDensity hf_flip
  have hratio_meas :
      Measurable (Function.uncurry fun y x ↦ f x y / fstMarginalDensity (fun y x ↦ f x y) y) :=
    hf_flip.div (hd_meas.comp measurable_fst)
  have hfiber_meas : Measurable fun x : ℝ ↦ f x y := by
    exact hf.comp (measurable_id.prodMk measurable_const)
  have hfiber_lt_top : ∫⁻ x, f x y ∂(volume : Measure ℝ) < ⊤ := by
    simpa [d, fstMarginalDensity] using hy_top
  have hfiber_ae_lt_top : ∀ᵐ x ∂(volume : Measure ℝ), f x y < ⊤ :=
    ae_lt_top hfiber_meas hfiber_lt_top.ne
  have hd_ne_zero : d ≠ 0 := ne_of_gt hy_pos
  have hratio_ae_lt_top : ∀ᵐ x ∂(volume : Measure ℝ), f x y / d < ⊤ := by
    filter_upwards [hfiber_ae_lt_top] with x hx
    exact ENNReal.div_lt_top hx.ne hd_ne_zero
  have hden :
      (∫ x, (f x y).toReal ∂(volume : Measure ℝ)) = d.toReal := by
    rw [integral_toReal hfiber_meas.aemeasurable hfiber_ae_lt_top]
    simp [d, fstMarginalDensity]
  have hkernel_integrand :
      (fun x : ℝ ↦ ((f x y / d).toReal) * h x) =
        fun x ↦ (h x * (f x y).toReal) / d.toReal := by
    funext x
    rw [ENNReal.toReal_div, div_eq_mul_inv, div_eq_mul_inv]
    ring
  -- Proof comment: rewrite the kernel value as a `withDensity` measure on `volume`, convert the
  -- density to a real scalar, and then pull out the constant denominator.
  calc
    ∫ x, h x ∂(Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
        (fun y x ↦ f x y / fstMarginalDensity (fun y x ↦ f x y) y) y)
      = ∫ x, ((f x y / d).toReal) * h x ∂(volume : Measure ℝ) := by
          have hratio_fiber_meas :
              Measurable fun x ↦ f x y / fstMarginalDensity (fun y x ↦ f x y) y :=
            Measurable.of_uncurry_left hratio_meas
          rw [Kernel.withDensity_apply _ hratio_meas, Kernel.const_apply,
            integral_withDensity_eq_integral_toReal_smul hratio_fiber_meas]
          · simp [smul_eq_mul, d]
          · simpa [d] using hratio_ae_lt_top
    _ = ∫ x, (h x * (f x y).toReal) / d.toReal ∂(volume : Measure ℝ) := by
          rw [hkernel_integrand]
    _ = (∫ x, h x * (f x y).toReal ∂(volume : Measure ℝ)) / d.toReal := by
          rw [integral_div]
    _ = (∫ x, h x * (f x y).toReal) / (∫ x, (f x y).toReal) := by
          rw [hden]

variable {P}

-- Proof sketch: identify the conditional expectation of `h ∘ X` given `Y` with the integral of
-- `h` against the regular conditional distribution of `X` given `Y`, then use the joint-density
-- hypothesis to compute that conditional distribution by disintegrating the joint law of `(X, Y)`
-- along the second coordinate and normalizing by the marginal density of `Y`.
/-- If `X` and `Y` have joint Lebesgue density `f` and `h(X)` is
integrable, then the conditional expectation of `h(X)` given `Y` is almost surely the ratio of the
`x`-integral of `h(x) f(x, Y)` and the `x`-integral of `f(x, Y)`. -/
theorem condExp_comp_right_ae_eq_densityRatio
    {X Y : Ω → ℝ} {f : ℝ → ℝ → ENNReal} {h : ℝ → ℝ}
    (hf : Measurable fun z : ℝ × ℝ ↦ f z.1 z.2)
    (h_joint : HasLaw (fun ω ↦ (X ω, Y ω))
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
        fun z : ℝ × ℝ ↦ f z.1 z.2) P)
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hh_meas : Measurable h) (hh_int : Integrable (fun ω ↦ h (X ω)) P) :
    P[h ∘ X | MeasurableSpace.comap Y (borel ℝ)] =ᵐ[P]
      fun ω ↦
        (∫ x, h x * (f x (Y ω)).toReal) /
          (∫ x, (f x (Y ω)).toReal) := by
  let g : ℝ → ℝ → ENNReal := fun y x ↦ f x y
  have hg_meas : Measurable fun z : ℝ × ℝ ↦ g z.1 z.2 := by
    exact hf.comp measurable_swap
  have hswap_joint :
      HasLaw (fun ω ↦ (Y ω, X ω))
        (((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
          fun z : ℝ × ℝ ↦ g z.1 z.2) P := by
    have hswap_law :
        HasLaw Prod.swap
          (Measure.map Prod.swap
            ((((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
              fun z : ℝ × ℝ ↦ f z.1 z.2)))
          ((((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
            fun z : ℝ × ℝ ↦ f z.1 z.2)) := by
      exact ⟨measurable_swap.aemeasurable, rfl⟩
    -- Proof comment: swap the coordinates in the given joint law and rewrite the pushed-forward
    -- density using the swap transport lemma.
    change HasLaw (fun ω ↦ (Y ω, X ω))
      (((volume : Measure ℝ).prod volume).withDensity (fun z ↦ f z.2 z.1)) P
    rw [← map_swap_withDensity_jointDensity hf]
    exact hswap_law.comp h_joint
  have hcondKernel :
      condDistrib X Y P =ᵐ[P.map Y]
        Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
          (fun y x ↦ g y x / fstMarginalDensity g y) := by
    simpa [g] using
      (condDistrib_ae_eq_densityRatio
        (P := P) (X := Y) (Y := X) (f := g) hg_meas hswap_joint)
  have hpos :
      ∀ᵐ y ∂P.map Y, 0 < fstMarginalDensity g y := by
    simpa [g] using
      (fstMarginalDensity_pos_ae_of_jointDensity
        (P := P) (X := Y) (Y := X) (f := g) hg_meas hswap_joint)
  have hg_marginal_meas : Measurable (fstMarginalDensity g) :=
    measurable_fstMarginalDensity hg_meas
  have hY_law :=
    hasLaw_fst_of_jointDensity (P := P) (X := Y) (Y := X) (f := g)
      hg_meas hswap_joint
  have hfinite_ne_top : ∫⁻ y, fstMarginalDensity g y ∂(volume : Measure ℝ) ≠ ∞ := by
    have hfinite_univ :
        ((volume : Measure ℝ).withDensity (fstMarginalDensity g)) Set.univ ≠ ∞ := by
      simpa [hY_law.map_eq] using measure_ne_top (P.map Y) Set.univ
    simpa [withDensity_apply, Measure.restrict_univ] using hfinite_univ
  have hfinite_volume :
      ∀ᵐ y ∂(volume : Measure ℝ), fstMarginalDensity g y < ∞ :=
    ae_lt_top hg_marginal_meas hfinite_ne_top
  have hfinite :
      ∀ᵐ y ∂P.map Y, fstMarginalDensity g y < ∞ := by
    rw [hY_law.map_eq, ae_withDensity_iff hg_marginal_meas]
    filter_upwards [hfinite_volume] with y hy _
    exact hy
  have hcondInt :
      P[h ∘ X | MeasurableSpace.comap Y (borel ℝ)] =ᵐ[P]
        fun ω ↦ ∫ x, h x ∂condDistrib X Y P (Y ω) := by
    -- Proof comment: rewrite the conditional expectation as an integral against the regular
    -- conditional law of `X` given `Y`.
    rw [← BorelSpace.measurable_eq (α := ℝ)]
    exact condExp_ae_eq_integral_condDistrib hY_meas hX_meas.aemeasurable
      hh_meas.stronglyMeasurable hh_int
  have hkernel_comp :
      (fun ω ↦ condDistrib X Y P (Y ω)) =ᵐ[P]
        fun ω ↦
          Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
            (fun y x ↦ g y x / fstMarginalDensity g y) (Y ω) :=
    ae_eq_comp hY_meas.aemeasurable hcondKernel
  have hpos_comp :
      ∀ᵐ ω ∂P, 0 < fstMarginalDensity g (Y ω) :=
    ae_of_ae_map hY_meas.aemeasurable hpos
  have hfinite_comp :
      ∀ᵐ ω ∂P, fstMarginalDensity g (Y ω) < ∞ :=
    ae_of_ae_map hY_meas.aemeasurable hfinite
  filter_upwards [hcondInt, hkernel_comp, hpos_comp, hfinite_comp] with ω hω hκ hposω hfiniteω
  rw [hω, hκ]
  simpa [g] using
    integralCondKernelEqJointDensityRatio (f := f) (h := h) hf
      (y := Y ω) hposω hfiniteω

end ProbabilityTheory
