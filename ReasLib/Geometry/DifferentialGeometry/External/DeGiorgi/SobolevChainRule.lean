/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.UnitBallApproximationCore.Approximation
import ReasLib.MeasureTheory.Function.LpSpace.Nemytskii

/-!
# Sobolev chain rule on open sets

Given a C¹ function with bounded derivative, compose with a Sobolev function
on a neighborhood of each test support. Local approximation in L¹ is enough
even for an essentially bounded weak gradient. Joint substitution in L¹
gives convergence of the products appearing in the chain rule.
-/

noncomputable section

open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- On a finite-measure set one can lower the exponent while retaining
the actual function chosen as weak gradient. -/
def MemW1pWitness.monoExponent {p q : ℝ≥0∞} {Ω : Set E} {u : E → ℝ}
    {μ : Measure E} [IsFiniteMeasure (μ.restrict Ω)] (hw : MemW1pWitness p u Ω μ)
    (hq : q ≤ p) : MemW1pWitness q u Ω μ where
  memLp := hw.memLp.mono_exponent hq
  weakGrad := hw.weakGrad
  weakGrad_component_memLp i := (hw.weakGrad_component_memLp i).mono_exponent hq
  isWeakGrad := hw.isWeakGrad

private theorem chain_rule_smooth {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) (i : Fin d) (K : Set E) :
    HasWeakPartialDeriv i (fun x => deriv Φ (u x) * gradient u x i) (Φ ∘ u) K := by
  have he : (fun x => deriv Φ (u x) * gradient u x i) =
      fun x => fderiv ℝ (Φ ∘ u) x (EuclideanSpace.single i 1) := by
    funext x
    have ht := (hΦ.differentiable one_ne_zero (u x)).hasDerivAt.hasFDerivAt
    rw [gradient_apply_eq_fderiv_single,
      (ht.comp x (hu.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    simp [smul_eq_mul, mul_comm]
  rw [he]
  exact (HasWeakPartialDeriv.of_contDiff isOpen_univ (hΦ.comp hu)).mono (subset_univ _)

theorem lipschitz_of_deriv_bound {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {M : ℝ} (hM : ∀ t, |deriv Φ t| ≤ M) :
    LipschitzWith (NNReal.mk M ((abs_nonneg _).trans (hM 0))) Φ :=
  lipschitzWith_of_nnnorm_deriv_le (hΦ.differentiable one_ne_zero) fun t => by
    simp only [← NNReal.coe_le_coe, NNReal.coe_mk, coe_nnnorm]
    exact (Real.norm_eq_abs _).symm ▸ hM t

/-- A.e. convergence under Lᵖ bounds preserves a weak gradient. Test on
the compact support of each test function, where both convergences are
strong in L¹. No regularity or boundedness of the domain is needed. -/
def MemW1pWitness.ofDominatedLimit
    {Ω : Set E} {p : ℝ≥0∞} (hp : 1 ≤ p) {u : ℕ → E → ℝ}
    (w : ∀ n, MemW1pWitness p (u n) Ω)
    {F : E → ℝ} {G : E → E}
    (hF : MemLp F p (volume.restrict Ω)) (hG : MemLp G p (volume.restrict Ω))
    (hb : ∀ n, ∀ᵐ x ∂volume.restrict Ω, ‖u n x‖ ≤ ‖F x‖)
    (hb' : ∀ n, ∀ᵐ x ∂volume.restrict Ω, ‖(w n).weakGrad x‖ ≤ ‖G x‖)
    {f : E → ℝ} {g : E → E}
    (ht : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (ht' : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => (w n).weakGrad x) atTop (𝓝 (g x))) :
    MemW1pWitness p f Ω where
  memLp := hF.of_dominated_limit (fun n => (w n).memLp.aestronglyMeasurable) hb ht
  weakGrad := g
  weakGrad_component_memLp i :=
    (hG.of_dominated_limit (fun n => (w n).weakGrad_memLp.aestronglyMeasurable) hb' ht').eval_piLp i
  isWeakGrad i := by
    refine hasWeakPartialDeriv_iff_integral.mpr fun φ hs hc hsub => ?_
    let K := tsupport φ
    let _ : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.mpr hc.isCompact.measure_lt_top.ne
    have hm := Measure.restrict_mono_set volume hsub
    have h₀ : TendstoInLp 1 (volume.restrict K) u f :=
      ((hF.mono_measure hm).mono_exponent hp).tendstoInLp_of_dominated ENNReal.one_ne_top
        (fun n => ((w n).memLp.mono_measure hm).aestronglyMeasurable)
        (fun n => (hb n).filter_mono (ae_mono hm)) (ht.filter_mono (ae_mono hm))
    have h₁ : TendstoInLp 1 (volume.restrict K) (fun n => (w n).weakGrad) g :=
      ((hG.mono_measure hm).mono_exponent hp).tendstoInLp_of_dominated ENNReal.one_ne_top
        (fun n => ((w n).weakGrad_memLp.mono_measure hm).aestronglyMeasurable)
        (fun n => (hb' n).filter_mono (ae_mono hm)) (ht'.filter_mono (ae_mono hm))
    exact hasWeakPartialDeriv_iff_integral.mp
      (HasWeakPartialDeriv.of_tendstoInLp h₀ (h₁.eval_piLp i) fun n =>
        ((w n).isWeakGrad i).mono hsub) φ hs hc Subset.rfl

variable [NeZero d]

/-- The weak derivative formula is local. It does not require Φ to vanish at zero. -/
theorem MemW1pWitness.hasWeakPartialDeriv_comp {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : E → ℝ} (hw : MemW1pWitness p u Ω)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {M : ℝ} (hM : ∀ t, |deriv Φ t| ≤ M)
    (i : Fin d) :
    HasWeakPartialDeriv i (fun x => deriv Φ (u x) * hw.weakGrad x i) (Φ ∘ u) Ω := by
  refine hasWeakPartialDeriv_iff_integral.mpr fun φ hs hc ht => ?_
  let K := tsupport φ
  obtain ⟨R, _, hR⟩ := hc.isCompact.isBounded.subset_ball_lt 0 0
  let V := Ω ∩ ball (0 : E) R
  have hV : IsOpen V := hΩ.inter isOpen_ball
  let _ : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.mpr ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hc.isCompact.measure_lt_top.ne
  let w := (hw.restrict hV inter_subset_left).monoExponent hp
  obtain ⟨ψ, hψ, _, _, hu, hg⟩ := w.exists_smooth_approx_on_compact ENNReal.one_ne_top hV
    hc.isCompact (subset_inter ht hR) (Subset.rfl : K ⊆ K)
  have hbound (t : ℝ) : ‖Φ t‖ ≤ M * ‖t‖ + ‖Φ 0‖ := by
    have h := (lipschitz_of_deriv_bound hΦ hM).dist_le_mul t 0
    rw [dist_eq_norm, dist_zero_right] at h
    exact (norm_le_norm_sub_add (Φ t) (Φ 0)).trans (add_le_add_left h _)
  have h1 := hu.comp_of_norm_le_add ENNReal.one_ne_top hΦ.continuous hbound
  have h2 := hu.comp_smul_of_bounded (hg.eval_piLp i) ENNReal.one_ne_top
    (hΦ.continuous_deriv le_rfl) hM
  have hweak : HasWeakPartialDeriv i (fun x => deriv Φ (u x) * hw.weakGrad x i) (Φ ∘ u) K :=
    HasWeakPartialDeriv.of_tendstoInLp h1 h2 fun n =>
      chain_rule_smooth ((hψ n).of_le (by simp)) hΦ i K
  exact hasWeakPartialDeriv_iff_integral.mp hweak φ hs hc Subset.rfl

/-- Composition by a C¹ function of bounded derivative with prescribed Lᵖ value. -/
def MemW1pWitness.compOfMemLp {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : E → ℝ} (hw : MemW1pWitness p u Ω)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {M : ℝ} (hM : ∀ t, |deriv Φ t| ≤ M)
    (hm : MemLp (Φ ∘ u) p (volume.restrict Ω)) : MemW1pWitness p (Φ ∘ u) Ω where
  memLp := hm
  weakGrad := fun x => deriv Φ (u x) • hw.weakGrad x
  weakGrad_component_memLp i := by
    have h := hw.weakGrad_component_memLp i
    simp only [PiLp.smul_apply, smul_eq_mul]
    refine (h.norm.const_mul M).mono'
      (((hΦ.continuous_deriv le_rfl).comp_aestronglyMeasurable hw.memLp.aestronglyMeasurable).mul
        h.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  isWeakGrad i := hw.hasWeakPartialDeriv_comp hΩ hp hΦ hM i

def MemW1pWitness.comp {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : E → ℝ} (hw : MemW1pWitness p u Ω)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {M : ℝ} (hM : ∀ t, |deriv Φ t| ≤ M)
    (hΦ0 : Φ 0 = 0) : MemW1pWitness p (Φ ∘ u) Ω :=
  hw.compOfMemLp hΩ hp hΦ hM ((lipschitz_of_deriv_bound hΦ hM).comp_memLp hΦ0 hw.memLp)

def MemW1pWitness.compOfFinite {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {u : E → ℝ} (hw : MemW1pWitness p u Ω)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {M : ℝ} (hM : ∀ t, |deriv Φ t| ≤ M) :
    MemW1pWitness p (Φ ∘ u) Ω :=
  hw.compOfMemLp hΩ hp hΦ hM ((lipschitz_of_deriv_bound hΦ hM).comp_memLp_of_finite hw.memLp)

/-- A limit of uniformly Lipschitz C¹ substitutions. The value of the
limiting derivative can be specified even at corners of the limiting map. -/
def MemW1pWitness.compOfTendsto {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : E → ℝ} (hw : MemW1pWitness p u Ω)
    {Φ : ℕ → ℝ → ℝ} (hΦ : ∀ n, ContDiff ℝ 1 (Φ n)) (h0 : ∀ n, Φ n 0 = 0)
    {M : ℝ} (hM : ∀ n t, |deriv (Φ n) t| ≤ M) {F G : ℝ → ℝ}
    (ht : ∀ t, Tendsto (fun n => Φ n t) atTop (𝓝 (F t)))
    (hd : ∀ t, Tendsto (fun n => deriv (Φ n) t) atTop (𝓝 (G t))) :
    MemW1pWitness p (F ∘ u) Ω := by
  let w (n : ℕ) := hw.comp hΩ hp (hΦ n) (hM n) (h0 n)
  have hm := (abs_nonneg _).trans (hM 0 0)
  refine .ofDominatedLimit hp w (hw.memLp.const_smul M) (hw.weakGrad_memLp.const_smul M)
    ?_ ?_ (Eventually.of_forall fun x => ht (u x))
    (g := fun x => G (u x) • hw.weakGrad x)
    (Eventually.of_forall fun x => (hd (u x)).smul_const _)
  · intro n
    refine Eventually.of_forall fun x => ?_
    have h := (lipschitz_of_deriv_bound (hΦ n) (hM n)).dist_le_mul (u x) 0
    rw [h0, dist_zero_right, dist_zero_right] at h
    simpa only [comp_apply, NNReal.coe_mk, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hm] using h
  · intro n
    refine Eventually.of_forall fun x => ?_
    change ‖deriv (Φ n) (u x) • hw.weakGrad x‖ ≤ ‖M • hw.weakGrad x‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM n _) (norm_nonneg _)

theorem sobolev_chain_rule_unitBall
    {u : E → ℝ}
    (hw : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (i : Fin d)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : Φ 0 = 0)
    (hΦ'_bdd : ∃ M, ∀ t, |deriv Φ t| ≤ M) :
    HasWeakPartialDeriv (d := d) i
      (fun x => deriv Φ (u x) * hw.weakGrad x i)
      (fun x => Φ (u x))
      (Metric.ball (0 : E) 1) := by
  obtain ⟨M, hM⟩ := hΦ'_bdd
  exact ((hw.comp isOpen_ball (by norm_num) (hΦ.of_le (by simp)) hM hΦ0).isWeakGrad i)

theorem sobolev_chain_rule
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} {g : E → ℝ} {i : Fin d}
    (hwd : HasWeakPartialDeriv (d := d) i g u Ω)
    (hu : MemW1p 2 u Ω)
    (hg_Lp : MemLp g 2 (volume.restrict Ω))
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : Φ 0 = 0)
    (hΦ'_bdd : ∃ M, ∀ t, |deriv Φ t| ≤ M) :
    HasWeakPartialDeriv (d := d) i (fun x => deriv Φ (u x) * g x) (fun x => Φ (u x)) Ω := by
  obtain ⟨M, hM⟩ := hΦ'_bdd
  let hw := hu.someWitness
  have he := HasWeakPartialDeriv.ae_eq hΩ (hw.isWeakGrad i) hwd
    ((hw.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
    (hg_Lp.locallyIntegrable (by norm_num))
  exact ((hw.comp hΩ (by norm_num) (hΦ.of_le (by simp)) hM hΦ0).isWeakGrad i).congr_ae
    EventuallyEq.rfl (he.mono fun x hx => congrArg (deriv Φ (u x) * ·) hx)

end DeGiorgi
