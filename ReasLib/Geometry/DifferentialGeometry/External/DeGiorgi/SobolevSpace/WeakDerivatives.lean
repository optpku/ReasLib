/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
import ReasLib.MeasureTheory.Function.LpConvergence
import ReasLib.Analysis.Distribution.WeakDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Integral.LocalIntegrationByParts
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.WholeSpaceSobolev
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Chapter 02: Sobolev Weak-Derivative Layer

This module defines weak derivatives and proves their basic closure and
uniqueness properties.
-/

noncomputable section

open MeasureTheory Filter Topology Function
open scoped Pointwise ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `HasWeakPartialDeriv i g f Ω` means that `g` is the weak partial derivative
of `f` with respect to coordinate `i` on `Ω`. -/
abbrev HasWeakPartialDeriv (i : Fin d) (g f : E → ℝ) (Ω : Set E) : Prop :=
  HasWeakDerivOn (volume.restrict Ω) Ω (EuclideanSpace.single i 1) f g

/-- `HasWeakGrad G f Ω` means that `G` is the weak gradient of `f` on `Ω`. -/
def HasWeakGrad (G : E → E) (f : E → ℝ) (Ω : Set E) : Prop :=
  ∀ i : Fin d, HasWeakPartialDeriv i (fun x => G x i) f Ω

/-- `HasWeakDiv g F Ω` means that `g` is the weak divergence of `F` on `Ω`. -/
def HasWeakDiv (g : E → ℝ) (F : E → E) (Ω : Set E) : Prop :=
  ∀ φ : E → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ Ω →
    ∫ x in Ω, (∑ i, F x i * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) =
      -∫ x in Ω, g x * φ x

omit [NeZero d] in
/-- Uniqueness needs only local integrability in the open set. -/
theorem HasWeakPartialDeriv.ae_eq_of_locallyIntegrableOn {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin d} {g₁ g₂ f : E → ℝ}
    (h1 : HasWeakPartialDeriv i g₁ f Ω) (h2 : HasWeakPartialDeriv i g₂ f Ω)
    (hg₁ : LocallyIntegrableOn g₁ Ω volume)
    (hg₂ : LocallyIntegrableOn g₂ Ω volume) :
    g₁ =ᵐ[volume.restrict Ω] g₂ := by
  apply hΩ.ae_eq_restrict_of_setIntegral_contDiff_mul_eq hg₁ hg₂
  intro φ hφ hc hs
  exact neg_injective ((h1 φ hφ hc hs).symm.trans (h2 φ hφ hc hs))

omit [NeZero d] in
/-- A weak partial derivative on an open set is unique up to a.e. equality. -/
theorem HasWeakPartialDeriv.ae_eq {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin d} {g₁ g₂ f : E → ℝ}
    (h1 : HasWeakPartialDeriv i g₁ f Ω) (h2 : HasWeakPartialDeriv i g₂ f Ω)
    (hg₁ : LocallyIntegrable g₁ (volume.restrict Ω))
    (hg₂ : LocallyIntegrable g₂ (volume.restrict Ω)) :
    g₁ =ᵐ[volume.restrict Ω] g₂ := by
  exact h1.ae_eq_of_locallyIntegrableOn hΩ h2
    (locallyIntegrableOn_of_locallyIntegrable_restrict hg₁)
    (locallyIntegrableOn_of_locallyIntegrable_restrict hg₂)

omit [NeZero d] in
/-- Classical `C¹` derivatives give weak derivatives on open sets. -/
theorem HasWeakPartialDeriv.of_contDiff {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin d} {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    HasWeakPartialDeriv i (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) f Ω := by
  intro φ hφ hc hs
  exact DifferentialGeometry.Analysis.integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn
    hΩ hf.contDiffOn (hφ.of_le (by simp)) hc hs (EuclideanSpace.single i 1)

omit [NeZero d] in
/-- The test support localizes both integrals, even for domains that are not measurable. -/
theorem hasWeakPartialDeriv_iff_integral {i : Fin d} {f g : E → ℝ} {Ω : Set E} :
    HasWeakPartialDeriv i g f Ω ↔
      ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ x, f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) = -∫ x, g x * φ x := by
  unfold HasWeakPartialDeriv HasWeakDerivOn
  refine forall_congr' fun φ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hs => ?_
  have hl : ∀ x, x ∉ Ω → f x * fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 := by
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h)), zero_apply, mul_zero]
  have hr : ∀ x, x ∉ Ω → g x * φ x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hl,
    setIntegral_eq_integral_of_forall_compl_eq_zero hr]

omit [NeZero d] in
theorem HasWeakPartialDeriv.mono {Ω Ω' : Set E} {i : Fin d} {g f : E → ℝ}
    (hf : HasWeakPartialDeriv i g f Ω) (hsub : Ω' ⊆ Ω) :
    HasWeakPartialDeriv i g f Ω' :=
  hasWeakPartialDeriv_iff_integral.mpr fun φ hs hc ht =>
    hasWeakPartialDeriv_iff_integral.mp hf φ hs hc (ht.trans hsub)

omit [NeZero d] in
@[deprecated_arg hΩ' _hΩ' (since := "2026-12-15")]
theorem HasWeakPartialDeriv.restrict {Ω Ω' : Set E}
    (_hΩ' : IsOpen Ω') (h_sub : Ω' ⊆ Ω)
    {i : Fin d} {g f : E → ℝ}
    (hf : HasWeakPartialDeriv i g f Ω) :
    HasWeakPartialDeriv i g f Ω' := by
  exact hf.mono h_sub

omit [NeZero d] in
/-- The weak derivative relation is stable under joint Lᵖ limits. Compact
support places the tests in the dual exponent, even at the two endpoints. -/
theorem HasWeakPartialDeriv.of_tendstoInLp {Ω : Set E}
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] {i : Fin d} {f g : E → ℝ} {u v : ℕ → E → ℝ}
    (hu : TendstoInLp p (volume.restrict Ω) u f)
    (hv : TendstoInLp p (volume.restrict Ω) v g)
    (hw : ∀ n, HasWeakPartialDeriv i (v n) (u n) Ω) :
    HasWeakPartialDeriv i g f Ω := by
  let q := (1 - p⁻¹)⁻¹
  have hq : p.HolderConjugate q := by
    rw [ENNReal.holderConjugate_iff, show q = (1 - p⁻¹)⁻¹ from rfl, inv_inv]
    exact add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr hp.out)
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  intro φ hs hc ht
  have hφ : MemLp φ q (volume.restrict Ω) :=
    (hs.continuous.memLp_of_hasCompactSupport hc).restrict Ω
  have hd : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) q
      (volume.restrict Ω) :=
    (((hs.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (EuclideanSpace.single i 1))).restrict Ω
  exact tendsto_nhds_unique (hu.integral_mul (TendstoInLp.const hd))
    ((hv.integral_mul (TendstoInLp.const hφ)).neg.congr'
      (Eventually.of_forall fun n => (hw n φ hs hc ht).symm))

omit [NeZero d] in
/-- A seminorm formulation of the same closed graph property. -/
theorem HasWeakPartialDeriv.of_tendsto_eLpNorm_sub
    {Ω : Set E}
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {i : Fin d} {f g : E → ℝ} {ψ : ℕ → E → ℝ} {gψ : ℕ → E → ℝ}
    (hf_memLp : MemLp f p (volume.restrict Ω))
    (hg_memLp : MemLp g p (volume.restrict Ω))
    (hψ_wd : ∀ n, HasWeakPartialDeriv i (gψ n) (ψ n) Ω)
    (hψ_fun_memLp : ∀ n, MemLp (fun x => ψ n x - f x) p (volume.restrict Ω))
    (hψ_fun :
      Tendsto (fun n => eLpNorm (fun x => ψ n x - f x) p (volume.restrict Ω))
        atTop (nhds 0))
    (hψ_grad_memLp : ∀ n, MemLp (fun x => gψ n x - g x) p (volume.restrict Ω))
    (hψ_grad :
      Tendsto (fun n => eLpNorm (fun x => gψ n x - g x) p (volume.restrict Ω))
        atTop (nhds 0)) :
    HasWeakPartialDeriv i g f Ω := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  exact HasWeakPartialDeriv.of_tendstoInLp
    (TendstoInLp.of_tendsto_eLpNorm_sub hf_memLp hψ_fun_memLp hψ_fun)
    (TendstoInLp.of_tendsto_eLpNorm_sub hg_memLp hψ_grad_memLp hψ_grad) hψ_wd

omit [NeZero d] in
/-- `L^p`-closure of weak partial derivatives on an open set, for `1 < p < ∞`. -/
@[deprecated_arg hΩ _hΩ (since := "2026-12-15")]
theorem HasWeakPartialDeriv.of_eLpNormApprox_p
    {Ω : Set E} (_hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {i : Fin d} {f g : E → ℝ} {ψ : ℕ → E → ℝ} {gψ : ℕ → E → ℝ}
    (hf_memLp : MemLp f (ENNReal.ofReal p) (volume.restrict Ω))
    (hg_memLp : MemLp g (ENNReal.ofReal p) (volume.restrict Ω))
    (hψ_wd : ∀ n, HasWeakPartialDeriv i (gψ n) (ψ n) Ω)
    (hψ_fun_memLp : ∀ n, MemLp (fun x => ψ n x - f x) (ENNReal.ofReal p) (volume.restrict Ω))
    (hψ_fun :
      Tendsto (fun n => eLpNorm (fun x => ψ n x - f x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0))
    (hψ_grad_memLp : ∀ n, MemLp (fun x => gψ n x - g x) (ENNReal.ofReal p) (volume.restrict Ω))
    (hψ_grad :
      Tendsto (fun n => eLpNorm (fun x => gψ n x - g x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0)) :
    HasWeakPartialDeriv i g f Ω := by
  exact HasWeakPartialDeriv.of_tendsto_eLpNorm_sub (by simpa using ENNReal.ofReal_le_ofReal hp.le)
    hf_memLp hg_memLp hψ_wd hψ_fun_memLp hψ_fun hψ_grad_memLp hψ_grad

/-! ### Algebra of weak partial derivatives -/

omit [NeZero d] in
theorem HasWeakPartialDeriv.congr_ae
    {j : Fin d} {g f g' f' : E → ℝ} {Ω : Set E}
    (h : HasWeakPartialDeriv (d := d) j g f Ω)
    (hf : f =ᵐ[(volume : Measure E).restrict Ω] f')
    (hg : g =ᵐ[(volume : Measure E).restrict Ω] g') :
    HasWeakPartialDeriv (d := d) j g' f' Ω := by
  exact HasWeakDerivOn.congr_ae h hf hg

omit [NeZero d] in
theorem HasWeakPartialDeriv.const_smul
    {j : Fin d} {g f : E → ℝ} {Ω : Set E}
    (h : HasWeakPartialDeriv (d := d) j g f Ω) (c : ℝ) :
    HasWeakPartialDeriv (d := d) j
      (fun x => c • g x) (fun x => c • f x) Ω := by
  intro φ hφ hc hs
  simp only [smul_eq_mul, mul_assoc, integral_const_mul, h φ hφ hc hs, mul_neg]

omit [NeZero d] in
theorem HasWeakPartialDeriv.add
    {j : Fin d} {f₁ f₂ g₁ g₂ : E → ℝ} {Ω : Set E}
    (h₁ : HasWeakPartialDeriv (d := d) j g₁ f₁ Ω)
    (h₂ : HasWeakPartialDeriv (d := d) j g₂ f₂ Ω)
    (hf₁ : LocallyIntegrable f₁ ((volume : Measure E).restrict Ω))
    (hf₂ : LocallyIntegrable f₂ ((volume : Measure E).restrict Ω))
    (hg₁ : LocallyIntegrable g₁ ((volume : Measure E).restrict Ω))
    (hg₂ : LocallyIntegrable g₂ ((volume : Measure E).restrict Ω)) :
    HasWeakPartialDeriv (d := d) j (g₁ + g₂) (f₁ + f₂) Ω := by
  intro φ hφ hc hs
  have hd : Continuous (fun x => (fderiv ℝ φ x) (EuclideanSpace.single j (1 : ℝ))) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc := hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j (1 : ℝ))
  simp only [Pi.add_apply, add_mul]
  erw [integral_add (hf₁.integrable_smul_right_of_hasCompactSupport hd hdc)
      (hf₂.integrable_smul_right_of_hasCompactSupport hd hdc),
    integral_add (hg₁.integrable_smul_right_of_hasCompactSupport hφ.continuous hc)
      (hg₂.integrable_smul_right_of_hasCompactSupport hφ.continuous hc),
    h₁ φ hφ hc hs, h₂ φ hφ hc hs, neg_add]
  rfl

omit [NeZero d] in
theorem HasWeakPartialDeriv.sub
    {j : Fin d} {f₁ f₂ g₁ g₂ : E → ℝ} {Ω : Set E}
    (h₁ : HasWeakPartialDeriv j g₁ f₁ Ω) (h₂ : HasWeakPartialDeriv j g₂ f₂ Ω)
    (hf₁ : LocallyIntegrable f₁ (volume.restrict Ω))
    (hf₂ : LocallyIntegrable f₂ (volume.restrict Ω))
    (hg₁ : LocallyIntegrable g₁ (volume.restrict Ω))
    (hg₂ : LocallyIntegrable g₂ (volume.restrict Ω)) :
    HasWeakPartialDeriv j (g₁ - g₂) (f₁ - f₂) Ω := by
  simpa only [← Pi.smul_def, neg_one_smul, sub_eq_add_neg] using!
    h₁.add (h₂.const_smul (-1)) hf₁ (hf₂.smul (-1 : ℝ))
      hg₁ (hg₂.smul (-1 : ℝ))

end DeGiorgi
