/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.MeasureTheory.Function.StronglyMeasurable.Separate
public import ReasLib.MeasureTheory.Integral.Schur
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Bilinear integrals on L²

A uniformly bounded family of bilinear maps defines a bounded bilinear
integral. It suffices that all evaluations on fixed vectors are measurable.
-/

public section

noncomputable section

open Filter

namespace MeasureTheory

/-- An L² bound for an integral dominated by a product, also on submeasures. -/
theorem Lp.norm_integral_le_of_bound_mul {P X Y Z : Type*} [MeasurableSpace P]
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {μ ν : Measure P} (hν : ν ≤ μ) (u : Lp X 2 μ) (v : Lp Y 2 μ)
    {C : ℝ} (hC : 0 ≤ C) {f : P → Z}
    (hf : ∀ᵐ t ∂ν, ‖f t‖ ≤ C * ‖u t‖ * ‖v t‖) :
    ‖∫ t, f t ∂ν‖ ≤ C * ‖u‖ * ‖v‖ := by
  have hu := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hv := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hu₀ : 0 ≤ᵐ[μ] fun t => ‖u t‖ ^ 2 := Eventually.of_forall fun _ => sq_nonneg _
  have hv₀ : 0 ≤ᵐ[μ] fun t => ‖v t‖ ^ 2 := Eventually.of_forall fun _ => sq_nonneg _
  have h := norm_integral_sq_le_integral_mul
    ((hu.mono_measure hν).const_mul (C ^ 2)) (hv.mono_measure hν)
    (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hv₀.filter_mono (ae_mono hν))
    (h := f) (hf.mono fun t ht => by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) ht 2)
  rw [integral_const_mul] at h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ C * ‖u‖ * ‖v‖)).mp
  rw [mul_pow, mul_pow, Lp.norm_def, Lp.norm_def,
    ← (Lp.memLp u).integral_norm_sq_eq_eLpNorm_toReal_sq,
    ← (Lp.memLp v).integral_norm_sq_eq_eLpNorm_toReal_sq]
  exact h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (integral_mono_measure hν hu₀ hu) (sq_nonneg _))
    (integral_mono_measure hν hv₀ hv) (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)))

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem integrable_bilinear_of_apply_aestronglyMeasurable
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (B : P → X →L[ℝ] Y →L[ℝ] Z)
    (hB : ∀ x y, AEStronglyMeasurable (fun t => B t x y) μ)
    {C : ℝ} (hC : ∀ᵐ t ∂μ, ‖B t‖ ≤ C)
    {u : P → X} (hu : MemLp u 2 μ) {v : P → Y} (hv : MemLp v 2 μ) :
    Integrable (fun t => B t (u t) (v t)) μ := by
  have hmeas : AEStronglyMeasurable (fun t => B t (u t) (v t)) μ := by
    refine aestronglyMeasurable_apply_of_ae_continuous (F := fun t => B t (u t)) ?_
      (Eventually.of_forall fun _ => (B _ _).continuous) hv.aestronglyMeasurable
    exact fun y => aestronglyMeasurable_apply_of_ae_continuous (F := fun t x => B t x y)
      (fun x => hB x y) (Eventually.of_forall fun t => ((B t).flip y).continuous)
      hu.aestronglyMeasurable
  refine ((hu.norm.integrable_mul hv.norm).const_mul C).mono' hmeas ?_
  filter_upwards [hC] with t ht
  exact ((B t).le_opNorm₂ (u t) (v t)).trans (by rw [Pi.mul_apply, ← mul_assoc]; gcongr)

namespace Lp

/-- Integrate a bounded field of bilinear maps against two L² sections. -/
def integralBilinear {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (B : P → X →L[ℝ] Y →L[ℝ] Z) (hB : ∀ x y, AEStronglyMeasurable (fun t => B t x y) μ)
    {C : ℝ} (hC : ∀ᵐ t ∂μ, ‖B t‖ ≤ C) : Lp X 2 μ →L[ℝ] Lp Y 2 μ →L[ℝ] Z := by
  have hi (u : Lp X 2 μ) (v : Lp Y 2 μ) := integrable_bilinear_of_apply_aestronglyMeasurable
    B hB hC (Lp.memLp u) (Lp.memLp v)
  refine (LinearMap.mk₂ ℝ (fun (u : Lp X 2 μ) (v : Lp Y 2 μ) => ∫ t, B t (u t) (v t) ∂μ)
    ?_ ?_ ?_ ?_).mkContinuous₂ (max C 0) ?_
  · intro u u' v
    rw [← integral_add (hi u v) (hi u' v)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u u'] with t ht
    rw [ht, Pi.add_apply, map_add, add_apply]
  · intro r u v
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul r u] with t ht
    rw [ht, Pi.smul_apply, map_smul, smul_apply]
  · intro u v v'
    rw [← integral_add (hi u v) (hi u v')]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add v v'] with t ht
    rw [ht, Pi.add_apply, map_add]
  · intro r u v
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul r v] with t ht
    rw [ht, Pi.smul_apply, map_smul]
  · intro u v
    refine norm_integral_le_of_bound_mul le_rfl u v (le_max_right C 0) (f := fun t => B t (u t) (v t)) ?_
    filter_upwards [hC] with t ht
    exact ((B t).le_opNorm₂ _ _).trans (by gcongr; exact le_max_of_le_left ht)

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (B : P → X →L[ℝ] Y →L[ℝ] Z) (hB : ∀ x y, AEStronglyMeasurable (fun t => B t x y) μ)
    {C : ℝ} (hC : ∀ᵐ t ∂μ, ‖B t‖ ≤ C)

@[simp] theorem integralBilinear_apply (u : Lp X 2 μ) (v : Lp Y 2 μ) :
    integralBilinear B hB hC u v = ∫ t, B t (u t) (v t) ∂μ := by rfl

theorem norm_integralBilinear_le (hC₀ : 0 ≤ C) : ‖integralBilinear B hB hC‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ hC₀
  intro u v
  rw [integralBilinear_apply]
  refine norm_integral_le_of_bound_mul le_rfl u v hC₀ ?_
  filter_upwards [hC] with t ht
  exact ((B t).le_opNorm₂ _ _).trans (by gcongr)

end Lp

theorem norm_integral_bilinear_le_lp_norm
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (B : P → X →L[ℝ] Y →L[ℝ] Z)
    (hB : ∀ x y, AEStronglyMeasurable (fun t => B t x y) μ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ᵐ t ∂μ, ‖B t‖ ≤ C)
    (u : Lp X 2 μ) (v : Lp Y 2 μ) :
    ‖∫ t, B t (u t) (v t) ∂μ‖ ≤ C * (‖u‖ * ‖v‖) := by
  rw [← Lp.integralBilinear_apply B hB hC, ← mul_assoc]
  exact ((Lp.integralBilinear B hB hC).le_opNorm₂ u v).trans
    (by gcongr; exact Lp.norm_integralBilinear_le B hB hC hC0)

theorem continuous_integral_bilinear_lp_right
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (B : P → X →L[ℝ] Y →L[ℝ] Z)
    (hB : ∀ x y, AEStronglyMeasurable (fun t => B t x y) μ)
    {C : ℝ} (hC : ∀ᵐ t ∂μ, ‖B t‖ ≤ C) (u : Lp X 2 μ) :
    Continuous (fun v : Lp Y 2 μ => ∫ t, B t (u t) (v t) ∂μ) := by
  exact (Lp.integralBilinear B hB hC u).continuous

end MeasureTheory
