/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.AffineComposition
import ReasLib.MeasureTheory.Function.LpSeminorm.Affine
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.WeakDerivatives
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses
import Mathlib.Tactic.Ring

/-! # Pullback of weak gradients under translations and dilations -/

noncomputable section

open MeasureTheory Set

open scoped ENNReal

namespace DeGiorgi

open DifferentialGeometry.Analysis.Calculus

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem HasWeakPartialDeriv.comp_add_smul {j : Fin d} {g f : E → ℝ} {Ω : Set E}
    (h : HasWeakPartialDeriv j g f Ω) (b : E) {r : ℝ} (hr : r ≠ 0) :
    HasWeakPartialDeriv j (fun x => r * g (b + r • x))
      (fun x => f (b + r • x)) ((fun x => b + r • x) ⁻¹' Ω) := by
  intro φ hφ hφc hφs
  let S : E → E := fun x => b + r • x
  let Ω' := S ⁻¹' Ω
  let ψ : E → ℝ := fun z => φ (r⁻¹ • (z - b))
  let v : E := EuclideanSpace.single j 1
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_comp_affine_inverse b r hφ
  have hψc : HasCompactSupport ψ := hasCompactSupport_comp_affine_inverse b hr hφc
  have hψs : tsupport ψ ⊆ Ω :=
    tsupport_comp_affine_inverse_subset_of_preimage b hr hφs
  have hψS (x : E) : ψ (S x) = φ x := by
    simp [ψ, S, smul_smul, hr, sub_eq_add_neg, add_comm, add_assoc]
  have hD (x : E) : fderiv ℝ ψ (S x) v = r⁻¹ * fderiv ℝ φ x v := by
    simpa only [ψ, S, smul_eq_mul] using
      fderiv_comp_affine_inverse_at_image b hr ((hφ.differentiable (by simp)) x) v
  have hsource := h ψ hψ hψc hψs
  change (∫ x in Ω, f x * fderiv ℝ ψ x v) = -∫ x in Ω, g x * ψ x at hsource
  have htransport : (∫ x in Ω', f (S x) * fderiv ℝ ψ (S x) v) =
      -∫ x in Ω', g (S x) * ψ (S x) := by
    change (∫ x in (fun y => b + r • y) ⁻¹' Ω,
        f (b + r • x) * fderiv ℝ ψ (b + r • x) v) =
      -∫ x in (fun y => b + r • y) ⁻¹' Ω, g (b + r • x) * ψ (b + r • x)
    rw [Measure.setIntegral_preimage_add_smul volume b hr Ω (fun z => f z * fderiv ℝ ψ z v),
      Measure.setIntegral_preimage_add_smul volume b hr Ω (fun z => g z * ψ z),
      hsource, smul_neg]
  have hleft : (∫ x in Ω', f (S x) * fderiv ℝ ψ (S x) v) =
      r⁻¹ * ∫ x in Ω', f (S x) * fderiv ℝ φ x v := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by dsimp only; rw [hD x]; ring
  have hright : (∫ x in Ω', g (S x) * ψ (S x)) =
      ∫ x in Ω', g (S x) * φ x := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by dsimp only; rw [hψS x]
  rw [hleft, hright] at htransport
  have hscaled := congrArg (fun z : ℝ => r * z) htransport
  have hfactor : (∫ x in Ω', (r * g (S x)) * φ x) =
      r * ∫ x in Ω', g (S x) * φ x := by
    simp_rw [mul_assoc]
    exact integral_const_mul r _
  change (∫ x in Ω', f (S x) * fderiv ℝ φ x v) =
    -∫ x in Ω', (r * g (S x)) * φ x
  rw [hfactor]
  simpa only [← mul_assoc, mul_inv_cancel₀ hr, one_mul, mul_neg] using hscaled

def MemW1pWitness.compAddSmul
    {p : ℝ≥0∞} {f : E → ℝ} {Ω : Set E}
    (hf : MemW1pWitness p f Ω) (b : E) {r : ℝ} (hr : r ≠ 0) :
    MemW1pWitness p (fun x => f (b + r • x))
      ((fun x => b + r • x) ⁻¹' Ω) where
  memLp := hf.memLp.comp_add_smul b hr
  weakGrad := fun x => r • hf.weakGrad (b + r • x)
  weakGrad_component_memLp := by
    intro j
    simpa only [PiLp.smul_apply, smul_eq_mul] using
      ((hf.weakGrad_component_memLp j).comp_add_smul b hr).const_mul r
  isWeakGrad := by
    intro j
    simpa only [PiLp.smul_apply, smul_eq_mul] using
      (hf.isWeakGrad j).comp_add_smul b hr

theorem MemW1pWitness.compAddSmul_weakGrad
    {p : ℝ≥0∞} {f : E → ℝ} {Ω : Set E}
    (hf : MemW1pWitness p f Ω) (b : E) {r : ℝ} (hr : r ≠ 0) (x : E) :
    (hf.compAddSmul b hr).weakGrad x = r • hf.weakGrad (b + r • x) := rfl

theorem weakGrad_column_compAddSmul
    {ι : Type*} {p : ℝ≥0∞} {u : E → EuclideanSpace ℝ ι} {Ω : Set E}
    (hu : ∀ i : ι, MemW1pWitness p (fun x => u x i) Ω)
    (b : E) {r : ℝ} (hr : r ≠ 0) (x : E) (j : Fin d) :
    (WithLp.toLp 2 (fun i => ((hu i).compAddSmul b hr).weakGrad x j) :
      EuclideanSpace ℝ ι) =
      r • WithLp.toLp 2 (fun i => (hu i).weakGrad (b + r • x) j) := by
  ext i
  simp only [MemW1pWitness.compAddSmul, PiLp.smul_apply]


/-- Pure dilation. The derivative formula is definitional, including on
subdomains selected by restriction. -/
def MemW1pWitness.compSmul {p : ℝ≥0∞} {f : E → ℝ} {Ω : Set E}
    (hf : MemW1pWitness p f Ω) {r : ℝ} (hr : r ≠ 0) :
    MemW1pWitness p (fun x => f (r • x)) ((fun x => r • x) ⁻¹' Ω) where
  memLp := by simpa only [zero_add] using (hf.compAddSmul 0 hr).memLp
  weakGrad := fun x => r • hf.weakGrad (r • x)
  weakGrad_component_memLp i := by
    simpa only [compAddSmul_weakGrad, zero_add] using (hf.compAddSmul 0 hr).weakGrad_component_memLp i
  isWeakGrad i := by
    simpa only [compAddSmul_weakGrad, zero_add] using (hf.compAddSmul 0 hr).isWeakGrad i

/-- Pullback by the inverse affine map, keeping the gradient formula definitional. -/
def MemW1pWitness.compInvSmulSub {p : ℝ≥0∞} {f : E → ℝ} {Ω : Set E}
    (hf : MemW1pWitness p f Ω) (b : E) {r : ℝ} (hr : r ≠ 0) :
    MemW1pWitness p (fun x => f (r⁻¹ • (x - b))) ((fun x => r⁻¹ • (x - b)) ⁻¹' Ω) where
  memLp := by
    simpa only [sub_eq_neg_add, smul_add, smul_neg] using
      (hf.compAddSmul (-(r⁻¹ • b)) (inv_ne_zero hr)).memLp
  weakGrad := fun x => r⁻¹ • hf.weakGrad (r⁻¹ • (x - b))
  weakGrad_component_memLp i := by
    simpa only [compAddSmul_weakGrad, sub_eq_neg_add, smul_add, smul_neg] using
      (hf.compAddSmul (-(r⁻¹ • b)) (inv_ne_zero hr)).weakGrad_component_memLp i
  isWeakGrad i := by
    simpa only [compAddSmul_weakGrad, sub_eq_neg_add, smul_add, smul_neg] using
      (hf.compAddSmul (-(r⁻¹ • b)) (inv_ne_zero hr)).isWeakGrad i

theorem MemW01p.comp_add_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : E → ℝ} {Ω : Set E}
    (hf : MemW01p p f Ω) (b : E) {r : ℝ} (hr : r ≠ 0) :
    MemW01p p (fun x => f (b + r • x)) ((fun x => b + r • x) ⁻¹' Ω) := by
  obtain ⟨hw, φ, hs, hc, ht, h, hg⟩ := memW01p_iff_tendstoInLp.mp hf
  let S : E ≃ₜ E := (Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addLeft b)
  refine memW01p_iff_tendstoInLp.mpr
    ⟨hw.compAddSmul b hr, fun n x => φ n (b + r • x),
      fun n => (hs n).comp (contDiff_const.add (contDiff_const_smul r)),
      fun n => (hc n).comp_homeomorph S, ?_, h.comp_add_smul b hr, ?_⟩
  · exact fun n => (tsupport_comp_subset_preimage _ S.continuous).trans
      (preimage_mono (ht n))
  · have he (n : ℕ) : gradient (fun x => φ n (b + r • x)) =
        r • (fun x => gradient (φ n) (b + r • x)) := by
      ext x i
      have hS : HasFDerivAt (fun x : E => b + r • x)
          (r • ContinuousLinearMap.id ℝ E) x :=
        ((hasFDerivAt_id x).const_smul r).const_add b
      have hd := (((hs n).differentiable (by simp) _).hasFDerivAt.comp x hS).fderiv
      rw [gradient_apply_eq_fderiv_single]
      change fderiv ℝ (φ n ∘ (fun x => b + r • x)) x _ = _
      rw [hd, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul]
      exact congrArg (r • ·) (gradient_apply_eq_fderiv_single _ _ _).symm
    simp_rw [he]
    exact (hg.comp_add_smul b hr).const_smul r

theorem MemW01p.comp_inv_smul_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : E → ℝ} {Ω : Set E}
    (hf : MemW01p p f Ω) (b : E) {r : ℝ} (hr : r ≠ 0) :
    MemW01p p (fun x => f (r⁻¹ • (x - b))) ((fun x => r⁻¹ • (x - b)) ⁻¹' Ω) := by
  simpa only [sub_eq_neg_add, smul_add, smul_neg] using
    hf.comp_add_smul (-(r⁻¹ • b)) (inv_ne_zero hr)

end DeGiorgi
