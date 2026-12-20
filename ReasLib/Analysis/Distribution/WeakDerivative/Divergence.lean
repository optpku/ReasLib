/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Distribution.WeakDerivative
import Mathlib.Tactic.Linarith

/-! # Commuting weak derivatives with weighted divergence -/

public section

open Filter Set
open scoped ContDiff ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {μ : Measure E} {Ω : Set E}

/-- Differentiate a distributional equation in divergence form. -/
theorem integral_weak_deriv_divergence
    {ι : Type*} (s : Finset ι)
    (U W R DR : E → ℝ) (V H : ι → E → ℝ) (v w : E) (e : ι → E)
    (hU : HasWeakDerivOn μ Ω v U W)
    (hV : ∀ i ∈ s, HasWeakDerivOn μ Ω v (V i) (H i))
    (hR : HasWeakDerivOn μ Ω v R DR)
    (hbase : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∫ x, U x * fderiv ℝ φ x w ∂μ) =
        (∑ i ∈ s, ∫ x, V i x * fderiv ℝ φ x (e i) ∂μ) - ∫ x, R x * φ x ∂μ)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) :
    (∫ x, W x * fderiv ℝ φ x w ∂μ) =
      (∑ i ∈ s, ∫ x, H i x * fderiv ℝ φ x (e i) ∂μ) - ∫ x, DR x * φ x ∂μ := by
  have hd (z : E) : ContDiff ℝ ∞ (fun x => fderiv ℝ φ x z) :=
    (hφ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hc (z : E) : HasCompactSupport (fun x => fderiv ℝ φ x z) := hφc.fderiv_apply ℝ z
  have hs (z : E) : tsupport (fun x => fderiv ℝ φ x z) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ z).trans hφs
  have hu := hU.integral_fderiv_fderiv w hφ hφc hφs
  have hb := hbase (fun x => fderiv ℝ φ x v) (hd v) (hc v) (hs v)
  have hr := hR φ hφ hφc hφs
  have hsum : (∑ i ∈ s, ∫ x, V i x * fderiv ℝ (fun y => fderiv ℝ φ y v) x (e i) ∂μ) =
      -(∑ i ∈ s, ∫ x, H i x * fderiv ℝ φ x (e i) ∂μ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi =>
      (hV i hi).integral_fderiv_fderiv (e i) hφ hφc hφs
  rw [hb, hsum, hr] at hu
  linarith

variable [OpensMeasurableSpace E]

/-- Commute a derivative with the weighted terms of a divergence equation
without first differentiating the source or the flux in its divergence direction. -/
theorem integral_weak_deriv_weighted_divergence
    {ι : Type*} (s : Finset ι) (hΩ : IsOpen Ω)
    {U W R ρ L : E → ℝ} {V H A : ι → E → ℝ} (v w : E) (e : ι → E)
    (hU : LocallyIntegrable U μ) (hW : LocallyIntegrable W μ)
    (hR : LocallyIntegrable R μ)
    (hV : ∀ i ∈ s, LocallyIntegrable (V i) μ)
    (hH : ∀ i ∈ s, LocallyIntegrable (H i) μ)
    (hρ : ContDiffOn ℝ ∞ ρ Ω)
    (hA : ∀ i ∈ s, ContDiffOn ℝ ∞ (A i) Ω)
    (hspace : HasWeakDerivOn μ Ω v U W)
    (hsource : HasWeakDerivOn μ Ω w U R)
    (hflux : ∀ i ∈ s, HasWeakDerivOn μ Ω v (V i) (H i))
    (hbase : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → (∫ x, ρ x * U x * fderiv ℝ ψ x w ∂μ) =
        (∑ i ∈ s, ∫ x, A i x * V i x * fderiv ℝ ψ x (e i) ∂μ) -
          ∫ x, L x * ψ x ∂μ)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    (∫ x, ρ x * W x * fderiv ℝ φ x w ∂μ) =
      (∑ i ∈ s, ∫ x, (A i x * H i x + fderiv ℝ (A i) x v * V i x) *
        fderiv ℝ φ x (e i) ∂μ) + (∫ x, L x * fderiv ℝ φ x v ∂μ) +
        ∫ x, (fderiv ℝ ρ x v * R x +
          fderiv ℝ (fun y => fderiv ℝ ρ y v) x w * U x) * φ x ∂μ := by
  have hd (z : E) : ContDiff ℝ ∞ (fun x => fderiv ℝ φ x z) :=
    (hφ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hdc (z : E) : HasCompactSupport (fun x => fderiv ℝ φ x z) :=
    hφc.fderiv_apply ℝ z
  have hds (z : E) : tsupport (fun x => fderiv ℝ φ x z) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ z).trans hφs
  have hT := hspace.integral_mul_fderiv_fderiv hΩ hsource hU hW hR hρ hφ hφc hφs
  have hsum :
      (∑ i ∈ s, ∫ x, A i x * V i x * fderiv ℝ (fun y => fderiv ℝ φ y v) x (e i) ∂μ) =
        -(∑ i ∈ s, ∫ x, (A i x * H i x + fderiv ℝ (A i) x v * V i x) *
          fderiv ℝ φ x (e i) ∂μ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi =>
      ((hflux i hi).mul_contDiffOn hΩ (hA i hi) (hV i hi) (hH i hi)).integral_fderiv_fderiv
        (e i) hφ hφc hφs
  have hb := hbase (fun x => fderiv ℝ φ x v) (hd v) (hdc v) (hds v)
  rw [hsum] at hb
  linarith

/-- When the flux also has a weak derivative in its divergence direction,
all coefficient derivatives can be absorbed into a scalar source. -/
theorem integral_weak_deriv_weighted_divergence_eq_source
    {ι : Type*} (s : Finset ι) (hΩ : IsOpen Ω)
    {U W R ρ F DF : E → ℝ} {V H J A : ι → E → ℝ} (v w : E) (e : ι → E)
    (hU : LocallyIntegrable U μ) (hW : LocallyIntegrable W μ)
    (hR : LocallyIntegrable R μ) (hDF : LocallyIntegrable DF μ)
    (hV : ∀ i ∈ s, LocallyIntegrable (V i) μ)
    (hH : ∀ i ∈ s, LocallyIntegrable (H i) μ)
    (hJ : ∀ i ∈ s, LocallyIntegrable (J i) μ)
    (hρ : ContDiffOn ℝ ∞ ρ Ω)
    (hA : ∀ i ∈ s, ContDiffOn ℝ ∞ (A i) Ω)
    (hspace : HasWeakDerivOn μ Ω v U W)
    (htime : HasWeakDerivOn μ Ω w U R)
    (hflux : ∀ i ∈ s, HasWeakDerivOn μ Ω v (V i) (H i))
    (hdiv : ∀ i ∈ s, HasWeakDerivOn μ Ω (e i) (V i) (J i))
    (hsource : HasWeakDerivOn μ Ω v F DF)
    (hbase : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → (∫ x, ρ x * U x * fderiv ℝ ψ x w ∂μ) =
        (∑ i ∈ s, ∫ x, A i x * V i x * fderiv ℝ ψ x (e i) ∂μ) -
          ∫ x, F x * ψ x ∂μ)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    (∫ x, ρ x * W x * fderiv ℝ φ x w ∂μ) =
      (∑ i ∈ s, ∫ x, A i x * H i x * fderiv ℝ φ x (e i) ∂μ) -
        ∫ x, (DF x +
          (∑ i ∈ s, (fderiv ℝ (A i) x v * J i x +
            fderiv ℝ (fun y => fderiv ℝ (A i) y v) x (e i) * V i x)) -
          (fderiv ℝ ρ x v * R x +
            fderiv ℝ (fun y => fderiv ℝ ρ y v) x w * U x)) * φ x ∂μ := by
  let DA := fun i x => fderiv ℝ (A i) x v
  let DDA := fun i x => fderiv ℝ (DA i) x (e i)
  let Dρ := fun x => fderiv ℝ ρ x v
  let TDρ := fun x => fderiv ℝ Dρ x w
  let B := fun i x => DA i x * J i x + DDA i x * V i x
  let C := fun x => Dρ x * R x + TDρ x * U x
  have hDA (i) (hi : i ∈ s) : ContDiffOn ℝ ∞ (DA i) Ω :=
    ((hA i hi).fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hDDA (i) (hi : i ∈ s) : ContDiffOn ℝ ∞ (DDA i) Ω :=
    ((hDA i hi).fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hDρ : ContDiffOn ℝ ∞ Dρ Ω :=
    (hρ.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hTDρ : ContDiffOn ℝ ∞ TDρ Ω :=
    (hDρ.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hint {f c : E → ℝ} (hf : LocallyIntegrable f μ) (hc : ContinuousOn c Ω) :
      Integrable (fun x => c x * f x * φ x) μ :=
    hf.mul_test hc hφ.continuous hφc hφs
  have hB (i) (hi : i ∈ s) : Integrable (fun x => B i x * φ x) μ := by
    simp only [B, add_mul]
    exact (hint (hJ i hi) (hDA i hi).continuousOn).add
      (hint (hV i hi) (hDDA i hi).continuousOn)
  have hC : Integrable (fun x => C x * φ x) μ := by
    simp only [C, add_mul]
    exact (hint hR hDρ.continuousOn).add (hint hU hTDρ.continuousOn)
  have hDFI : Integrable (fun x => DF x * φ x) μ :=
    hDF.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  have hsplit (i) (hi : i ∈ s) :
      (∫ x, A i x * V i x * fderiv ℝ (fun y => fderiv ℝ φ y v) x (e i) ∂μ) =
        (∫ x, B i x * φ x ∂μ) - ∫ x, A i x * H i x * fderiv ℝ φ x (e i) ∂μ :=
    (hflux i hi).integral_mul_fderiv_fderiv hΩ (hdiv i hi) (hV i hi) (hH i hi) (hJ i hi)
      (hA i hi) hφ hφc hφs
  have hsum : (∫ x, (∑ i ∈ s, B i x) * φ x ∂μ) =
      ∑ i ∈ s, ∫ x, B i x * φ x ∂μ := by
    simp_rw [Finset.sum_mul]
    exact integral_finsetSum _ hB
  have hsumI : Integrable (fun x => (∑ i ∈ s, B i x) * φ x) μ := by
    simpa only [Finset.sum_mul] using integrable_finsetSum s hB
  have hS : (∫ x, (DF x + (∑ i ∈ s, B i x) - C x) * φ x ∂μ) =
      (∫ x, DF x * φ x ∂μ) + (∑ i ∈ s, ∫ x, B i x * φ x ∂μ) -
        ∫ x, C x * φ x ∂μ := by
    simp_rw [sub_mul, add_mul]
    have hplus : Integrable (fun x => DF x * φ x + (∑ i ∈ s, B i x) * φ x) μ :=
      hDFI.add hsumI
    rw [integral_sub hplus hC, integral_add hDFI hsumI, hsum]
  have hb := hbase (fun x => fderiv ℝ φ x v)
    ((hφ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const))
    (hφc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hφs)
  rw [hspace.integral_mul_fderiv_fderiv hΩ htime hU hW hR hρ hφ hφc hφs,
    Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, hsource φ hφ hφc hφs] at hb
  change (∫ x, C x * φ x ∂μ) - _ = _ at hb
  change _ = _ - ∫ x, (DF x + (∑ i ∈ s, B i x) - C x) * φ x ∂μ
  rw [hS]
  linarith

theorem exists_lp_weak_deriv_weighted_divergence [IsLocallyFiniteMeasure μ]
    {ι : Type*} (s : Finset ι) (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {U W R ρ F DF : E → ℝ} {V H J A : ι → E → ℝ} (v w : E) (e : ι → E)
    (hU : MemLp U p μ) (hW : LocallyIntegrable W μ)
    (hR : MemLp R p μ) (hDF : MemLp DF p μ)
    (hV : ∀ i ∈ s, MemLp (V i) p μ)
    (hH : ∀ i ∈ s, LocallyIntegrable (H i) μ)
    (hJ : ∀ i ∈ s, MemLp (J i) p μ)
    (hρ : ContDiffOn ℝ ∞ ρ Ω)
    (hA : ∀ i ∈ s, ContDiffOn ℝ ∞ (A i) Ω)
    (hDA : ∀ i ∈ s, MemLp (fun x => fderiv ℝ (A i) x v) ∞ μ)
    (hDDA : ∀ i ∈ s, MemLp (fun x =>
      fderiv ℝ (fun y => fderiv ℝ (A i) y v) x (e i)) ∞ μ)
    (hDρ : MemLp (fun x => fderiv ℝ ρ x v) ∞ μ)
    (hTDρ : MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ ρ y v) x w) ∞ μ)
    (hspace : HasWeakDerivOn μ Ω v U W)
    (htime : HasWeakDerivOn μ Ω w U R)
    (hflux : ∀ i ∈ s, HasWeakDerivOn μ Ω v (V i) (H i))
    (hdiv : ∀ i ∈ s, HasWeakDerivOn μ Ω (e i) (V i) (J i))
    (hsource : HasWeakDerivOn μ Ω v F DF)
    (hbase : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → (∫ x, ρ x * U x * fderiv ℝ ψ x w ∂μ) =
        (∑ i ∈ s, ∫ x, A i x * V i x * fderiv ℝ ψ x (e i) ∂μ) -
          ∫ x, F x * ψ x ∂μ) :
    ∃ S : Lp ℝ p μ,
      (S =ᵐ[μ] fun x => DF x +
        (∑ i ∈ s, (fderiv ℝ (A i) x v * J i x +
          fderiv ℝ (fun y => fderiv ℝ (A i) y v) x (e i) * V i x)) -
        (fderiv ℝ ρ x v * R x +
          fderiv ℝ (fun y => fderiv ℝ ρ y v) x w * U x)) ∧
      ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ x, ρ x * W x * fderiv ℝ φ x w ∂μ) =
          (∑ i ∈ s, ∫ x, A i x * H i x * fderiv ℝ φ x (e i) ∂μ) -
            ∫ x, S x * φ x ∂μ := by
  let S := fun x => DF x +
    (∑ i ∈ s, (fderiv ℝ (A i) x v * J i x +
      fderiv ℝ (fun y => fderiv ℝ (A i) y v) x (e i) * V i x)) -
    (fderiv ℝ ρ x v * R x + fderiv ℝ (fun y => fderiv ℝ ρ y v) x w * U x)
  have hS : MemLp S p μ :=
    (hDF.add (memLp_finsetSum s fun i hi =>
      ((hDA i hi).mul (hJ i hi)).add ((hDDA i hi).mul (hV i hi)))).sub
      ((hDρ.mul hR).add (hTDρ.mul hU))
  refine ⟨hS.toLp S, hS.coeFn_toLp, ?_⟩
  intro φ hφ hφc hφs
  have heq := integral_weak_deriv_weighted_divergence_eq_source s hΩ v w e
    (hU.locallyIntegrable hp) hW (hR.locallyIntegrable hp) (hDF.locallyIntegrable hp)
    (fun i hi => (hV i hi).locallyIntegrable hp) hH
    (fun i hi => (hJ i hi).locallyIntegrable hp) hρ hA hspace htime hflux hdiv
    hsource hbase hφ hφc hφs
  refine heq.trans ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [hS.coeFn_toLp] with x hx
  rw [hx]


end MeasureTheory

end
