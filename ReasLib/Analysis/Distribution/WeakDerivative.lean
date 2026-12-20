/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Distribution.AEEqOfIntegral
public import ReasLib.Analysis.Calculus.ContDiff.Support
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weak directional derivatives and tests with compact support -/

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff ENNReal

namespace MeasureTheory

/-- A distributional derivative in direction v for the pairing with μ on Ω.
For a coordinate partial derivative take μ to be volume restricted to Ω.
Space-time equations use the same pairing on product measures. -/
def HasWeakDerivOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (Ω : Set E) (v : E) (f g : E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x, f x * fderiv ℝ φ x v ∂μ) = -∫ x, g x * φ x ∂μ

theorem ae_eq_of_integral_contDiff_mul_eq_on
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {S : Set E} (hS : IsOpen S) (hμS : ∀ᵐ x ∂μ, x ∈ S)
    {f g : E → ℝ} (hf : LocallyIntegrable f μ) (hg : LocallyIntegrable g μ)
    (hfg : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ S → (∫ x, f x * φ x ∂μ) = ∫ x, g x * φ x ∂μ) :
    f =ᵐ[μ] g := by
  have hh := hS.ae_eq_restrict_of_setIntegral_contDiff_mul_eq
    (hf.locallyIntegrableOn S) (hg.locallyIntegrableOn S)
    (fun φ hd hc hs => by
      rw [Measure.restrict_eq_self_of_ae_mem hμS]
      exact hfg φ hd hc hs)
  rwa [Measure.restrict_eq_self_of_ae_mem hμS] at hh

theorem lp_eq_of_integral_contDiff_mul_eq_on
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ] {S : Set E}
    (hS : IsOpen S) (hμS : ∀ᵐ x ∂μ, x ∈ S)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Lp ℝ p μ}
    (hfg : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ S → (∫ x, f x * φ x ∂μ) = ∫ x, g x * φ x ∂μ) : f = g := by
  apply Lp.ext
  exact ae_eq_of_integral_contDiff_mul_eq_on hS hμS
    ((Lp.memLp f).locallyIntegrable hp) ((Lp.memLp g).locallyIntegrable hp) hfg

theorem lp_eq_of_weak_deriv_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ] {S : Set E}
    (hS : IsOpen S) (hμS : ∀ᵐ x ∂μ, x ∈ S)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {U : E → ℝ} {R R' : Lp ℝ p μ} (v : E)
    (hR : HasWeakDerivOn μ S v U R)
    (hR' : HasWeakDerivOn μ S v U R') :
    R = R' := by
  apply lp_eq_of_integral_contDiff_mul_eq_on hS hμS hp
  intro φ hφ hφc hφs
  exact neg_injective ((hR φ hφ hφc hφs).symm.trans (hR' φ hφ hφc hφs))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {μ : Measure E} {Ω : Set E}

omit [MeasurableSpace E] in
private theorem fderiv_fderiv_apply_comm
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (x v w : E) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) x w =
      fderiv ℝ (fun y => fderiv ℝ φ y w) x v := by
  have hc : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_cast)
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x := (hc.differentiable (by norm_num)) x
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  rw [fderiv_fun_const, fderiv_fun_const]
  simp only [add_apply, ContinuousLinearMap.comp_apply, Pi.zero_apply, zero_apply, map_zero, zero_add]
  exact hφ.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    norm_cast) w v


/-- Move one derivative to the test function in any direction. -/
theorem HasWeakDerivOn.integral_fderiv_fderiv {U V : E → ℝ} {v : E}
    (h : HasWeakDerivOn μ Ω v U V) (w : E) {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    (∫ x, U x * fderiv ℝ (fun y => fderiv ℝ φ y v) x w ∂μ) =
      -∫ x, V x * fderiv ℝ φ x w ∂μ := by
  simp_rw [fderiv_fderiv_apply_comm hφ _ v w]
  exact h (fun x => fderiv ℝ φ x w)
    ((hφ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const))
    (hc.fderiv_apply ℝ w) ((tsupport_fderiv_apply_subset ℝ w).trans hs)

theorem integral_weak_deriv_fderiv_comm
    {U V R : E → ℝ} (v w : E)
    (hv : HasWeakDerivOn μ Ω v U V)
    (hw : HasWeakDerivOn μ Ω w U R)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) :
    (∫ x, V x * fderiv ℝ φ x w ∂μ) = ∫ x, R x * fderiv ℝ φ x v ∂μ := by
  apply neg_injective
  rw [← hv.integral_fderiv_fderiv w hφ hφc hφs, ← hw.integral_fderiv_fderiv v hφ hφc hφs]
  simp_rw [fderiv_fderiv_apply_comm hφ _ v w]

/-- Exchange weak partials, presupposing existence of only one mixed derivative. -/
theorem HasWeakDerivOn.swap {v w : E} {U V R G : E → ℝ}
    (hv : HasWeakDerivOn μ Ω v U V) (hw : HasWeakDerivOn μ Ω w U R)
    (h : HasWeakDerivOn μ Ω v R G) : HasWeakDerivOn μ Ω w V G := by
  intro φ hd hc hs
  exact (integral_weak_deriv_fderiv_comm v w hv hw hd hc hs).trans (h φ hd hc hs)

theorem ae_eq_of_weak_second_deriv_comm [FiniteDimensional ℝ E] [BorelSpace E]
    (hΩ : IsOpen Ω) (hμΩ : ∀ᵐ x ∂μ, x ∈ Ω)
    {U V W H K : E → ℝ} (v w : E)
    (hUv : HasWeakDerivOn μ Ω v U V)
    (hUw : HasWeakDerivOn μ Ω w U W)
    (hVw : HasWeakDerivOn μ Ω w V H)
    (hWv : HasWeakDerivOn μ Ω v W K)
    (hH : LocallyIntegrable H μ) (hK : LocallyIntegrable K μ) :
    H =ᵐ[μ] K := by
  apply ae_eq_of_integral_contDiff_mul_eq_on hΩ hμΩ hH hK
  intro φ hφ hφc hφs
  exact neg_injective ((hVw φ hφ hφc hφs).symm.trans
    ((hUv.swap hUw hWv) φ hφ hφc hφs))

theorem HasWeakDerivOn.congr_ae {v : E} {f g f' g' : E → ℝ}
    (h : HasWeakDerivOn μ Ω v f g) (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    HasWeakDerivOn μ Ω v f' g' := by
  intro φ hd hc hs
  exact (integral_congr_ae (hf.mono fun x hx => congrArg (· * fderiv ℝ φ x v) hx)).symm.trans
    ((h φ hd hc hs).trans (congrArg Neg.neg (integral_congr_ae
      (hg.mono fun x hx => congrArg (· * φ x) hx))))

variable [OpensMeasurableSpace E]

theorem HasWeakDerivOn.finset_sum {ι : Type*} (s : Finset ι)
    {v : E} {f g : ι → E → ℝ}
    (hf : ∀ i ∈ s, LocallyIntegrable (f i) μ)
    (hg : ∀ i ∈ s, LocallyIntegrable (g i) μ)
    (h : ∀ i ∈ s, HasWeakDerivOn μ Ω v (f i) (g i)) :
    HasWeakDerivOn μ Ω v (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) := by
  intro φ hd hc hs
  have hi (i) (hi : i ∈ s) : Integrable (fun x => f i x * fderiv ℝ φ x v) μ :=
    (hf i hi).integrable_smul_right_of_hasCompactSupport
      ((hd.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ v)
  have hj (i) (hi : i ∈ s) : Integrable (fun x => g i x * φ x) μ :=
    (hg i hi).integrable_smul_right_of_hasCompactSupport hd.continuous hc
  simp only [Finset.sum_mul]
  rw [integral_finsetSum s hi, integral_finsetSum s hj, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i hi => (h i hi) φ hd hc hs)

/-- Leibniz rule with a coefficient defined smoothly on the test domain. -/
theorem HasWeakDerivOn.mul_contDiffOn (hΩ : IsOpen Ω) {U V c : E → ℝ} {v : E}
    (hweak : HasWeakDerivOn μ Ω v U V) (hc : ContDiffOn ℝ ∞ c Ω)
    (hU : LocallyIntegrable U μ) (hV : LocallyIntegrable V μ) :
    HasWeakDerivOn μ Ω v (fun x => c x * U x)
      (fun x => c x * V x + fderiv ℝ c x v * U x) := by
  intro φ hφ hφc hφs
  let ψ := fun x => c x * φ x
  have hψs : tsupport ψ ⊆ Ω := tsupport_mul_subset_right.trans hφs
  have hψc : HasCompactSupport ψ := hφc.mul_left
  have hψ : ContDiff ℝ ∞ ψ :=
    (hc.mul hφ.contDiffOn).contDiff_of_tsupport_subset hΩ hψs
  have hdc : ContDiffOn ℝ ∞ (fun x => fderiv ℝ c x v) Ω :=
    (hc.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have heq : (fun x => U x * fderiv ℝ ψ x v) = fun x =>
      c x * U x * fderiv ℝ φ x v + fderiv ℝ c x v * U x * φ x := by
    ext x
    by_cases hx : x ∈ Ω
    · have hcd := (hc.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
      dsimp only [ψ]
      rw [fderiv_fun_mul hcd (hφ.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    · have hp : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h))
      have hdφ : fderiv ℝ φ x v = 0 := image_eq_zero_of_notMem_tsupport
        (f := fun y => fderiv ℝ φ y v)
        (fun h => hx (hφs (tsupport_fderiv_apply_subset ℝ v h)))
      have hdψ : fderiv ℝ ψ x v = 0 := image_eq_zero_of_notMem_tsupport
        (f := fun y => fderiv ℝ ψ y v)
        (fun h => hx (hψs (tsupport_fderiv_apply_subset ℝ v h)))
      simp only [hp, hdφ, hdψ, mul_zero, zero_add]
  have hI := hU.mul_test hc.continuousOn
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hφc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hφs)
  have hJ := hU.mul_test hdc.continuousOn
    hφ.continuous hφc hφs
  have hK := hV.mul_test hc.continuousOn
    hφ.continuous hφc hφs
  have ht := hweak ψ hψ hψc hψs
  rw [heq, integral_add hI hJ] at ht
  have hright : (∫ x, V x * ψ x ∂μ) = ∫ x, c x * V x * φ x ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp only [ψ]
    ring
  rw [hright] at ht
  simp_rw [add_mul]
  rw [integral_add hK hJ]
  linarith


/-- Integration by parts with a coefficient smooth only on the test domain.
The product rule accounts for both terms, including at a chart boundary. -/
theorem HasWeakDerivOn.integral_mul_fderiv_eq (hΩ : IsOpen Ω)
    {v : E} {g f a : E → ℝ} (hf : HasWeakDerivOn μ Ω v f g)
    (ha : ContDiffOn ℝ ∞ a Ω) (hi : LocallyIntegrable f μ) (hg : LocallyIntegrable g μ)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) :
    (∫ x, a x * f x * fderiv ℝ ψ x v ∂μ) =
      -((∫ x, fderiv ℝ a x v * f x * ψ x ∂μ) + ∫ x, a x * g x * ψ x ∂μ) := by
  have hd : ContinuousOn (fun x => fderiv ℝ a x v) Ω :=
    (((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp ha).2.clm_apply contDiffOn_const).continuousOn
  have hi' := (hi.integrableOn_isCompact hc).mul_test (hd.mono hs) hψ.continuous hc
  have hg' := (hg.integrableOn_isCompact hc).mul_test (ha.continuousOn.mono hs) hψ.continuous hc
  rw [(hf.mul_contDiffOn hΩ ha hi hg) ψ hψ hc hs]
  simp only [add_mul]
  rw [integral_add hg' hi', add_comm]


/-- Testing a weighted term against two derivatives splits off the derivative
of the coefficient. This applies both to the time derivative of a weighted
heat equation and to each term of an elliptic divergence. -/
theorem HasWeakDerivOn.integral_mul_fderiv_fderiv (hΩ : IsOpen Ω)
    {U W R ρ : E → ℝ} {v w : E}
    (hspace : HasWeakDerivOn μ Ω v U W) (hsource : HasWeakDerivOn μ Ω w U R)
    (hU : LocallyIntegrable U μ) (hW : LocallyIntegrable W μ) (hR : LocallyIntegrable R μ)
    (hρ : ContDiffOn ℝ ∞ ρ Ω) {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    (∫ x, ρ x * U x * fderiv ℝ (fun y => fderiv ℝ φ y v) x w ∂μ) =
      (∫ x, (fderiv ℝ ρ x v * R x +
        fderiv ℝ (fun y => fderiv ℝ ρ y v) x w * U x) * φ x ∂μ) -
        ∫ x, ρ x * W x * fderiv ℝ φ x w ∂μ := by
  have hd : ContDiff ℝ ∞ (fun x => fderiv ℝ φ x w) :=
    (hφ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hc := hφc.fderiv_apply ℝ w
  have hs := (tsupport_fderiv_apply_subset ℝ w).trans hφs
  have hDρ : ContDiffOn ℝ ∞ (fun x => fderiv ℝ ρ x v) Ω :=
    (hρ.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hS := (hsource.mul_contDiffOn hΩ hDρ hU hR) _ hφ hφc hφs
  have hT := (hspace.mul_contDiffOn hΩ hρ hU hW).integral_fderiv_fderiv w hφ hφc hφs
  simp_rw [add_mul] at hT
  rw [integral_add (hW.mul_test hρ.continuousOn hd.continuous hc hs)
    (hU.mul_test hDρ.continuousOn hd.continuous hc hs), hS] at hT
  rw [hT]
  ring

theorem exists_lp_weak_deriv_of_ae_eq_finite_sum [IsLocallyFiniteMeasure μ]
    {ι : Type*} (s : Finset ι) (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (v : E)
    (U : E → ℝ) (Y DY : ι → Lp ℝ p μ) (A : ι → E → ℝ)
    (hA : ∀ i ∈ s, MemLp (A i) ∞ μ)
    (hDA : ∀ i ∈ s, MemLp (fun x => fderiv ℝ (A i) x v) ∞ μ)
    (hAsmooth : ∀ i ∈ s, ContDiffOn ℝ ∞ (A i) Ω)
    (hY : ∀ i ∈ s, HasWeakDerivOn μ Ω v (Y i) (DY i))
    (hU : U =ᵐ[μ] fun x => ∑ i ∈ s, A i x * Y i x) :
    ∃ DU : Lp ℝ p μ,
      (DU =ᵐ[μ] fun x => ∑ i ∈ s,
        (A i x * DY i x + fderiv ℝ (A i) x v * Y i x)) ∧
      HasWeakDerivOn μ Ω v U DU := by
  let Q := fun i x => A i x * DY i x + fderiv ℝ (A i) x v * Y i x
  have hQ (i) (hi : i ∈ s) : MemLp (Q i) p μ :=
    ((hA i hi).mul (Lp.memLp (DY i))).add ((hDA i hi).mul (Lp.memLp (Y i)))
  have hsum : MemLp (fun x => ∑ i ∈ s, Q i x) p μ :=
    memLp_finsetSum s hQ
  refine ⟨hsum.toLp _, hsum.coeFn_toLp, ?_⟩
  exact (HasWeakDerivOn.finset_sum s
    (fun i hi => ((hA i hi).mul (r := p) (Lp.memLp (Y i))).locallyIntegrable hp)
    (fun i hi => (hQ i hi).locallyIntegrable hp)
    (fun i hi => (hY i hi).mul_contDiffOn hΩ (hAsmooth i hi)
      ((Lp.memLp (Y i)).locallyIntegrable hp) ((Lp.memLp (DY i)).locallyIntegrable hp))).congr_ae
        hU.symm hsum.coeFn_toLp.symm

end MeasureTheory

end
