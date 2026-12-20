/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.MeasureTheory.Function.LpConvergence
public import Mathlib.Analysis.Normed.Group.Indicator
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Pointwise bounds and Nemytskii operators on Lp

Mixed estimates allow different target spaces in each term. On a finite
measure space even a Lipschitz map with nonzero value at zero induces a map
on Lp with the same Lipschitz constant.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal

variable {Ω X Y Z W : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z] [NormedAddCommGroup W]

namespace MeasureTheory.Lp

def pointwiseNorm (f : Lp X p μ) : Lp ℝ p μ :=
  (Lp.memLp f).norm.toLp _

theorem coeFn_pointwiseNorm (f : Lp X p μ) :
    (pointwiseNorm f) =ᵐ[μ] fun t => ‖f t‖ :=
  (Lp.memLp f).norm.coeFn_toLp

@[simp] theorem norm_pointwiseNorm (f : Lp X p μ) : ‖(pointwiseNorm f)‖ = ‖f‖ := by
  rw [pointwiseNorm, Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
  exact Lp.aestronglyMeasurable f

variable [Fact (1 ≤ p)]

theorem norm_le_mul_add_mul_of_ae {h : Lp X p μ} {f : Lp Y p μ} {g : Lp Z p μ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (H : ∀ᵐ t ∂μ, ‖h t‖ ≤ a * ‖f t‖ + b * ‖g t‖) :
    ‖h‖ ≤ a * ‖f‖ + b * ‖g‖ := by
  let u := a • (pointwiseNorm f)
  let v := b • (pointwiseNorm g)
  refine le_trans (b := ‖u + v‖) (Lp.norm_le_norm_of_ae_le ?_) ?_
  · filter_upwards [H, Lp.coeFn_add u v, Lp.coeFn_smul a (pointwiseNorm f),
      Lp.coeFn_smul b (pointwiseNorm g), coeFn_pointwiseNorm f, coeFn_pointwiseNorm g]
      with t ht huv hu hv hf hg
    apply le_trans ht
    simp only [huv, u, v, Pi.add_apply, hu, hv, Pi.smul_apply, hf, hg, smul_eq_mul]
    exact Real.le_norm_self _
  · simpa only [u, v, norm_smul, norm_pointwiseNorm, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb] using norm_add_le u v

theorem norm_le_three_terms_of_ae {h : Lp X p μ} {f : Lp Y p μ}
    {g : Lp Z p μ} {k : Lp W p μ} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (H : ∀ᵐ t ∂μ, ‖h t‖ ≤ a * ‖f t‖ + b * ‖g t‖ + c * ‖k t‖) :
    ‖h‖ ≤ a * ‖f‖ + b * ‖g‖ + c * ‖k‖ := by
  let u := a • (pointwiseNorm f)
  let v := b • (pointwiseNorm g)
  have hnorm : ‖u + v‖ ≤ a * ‖f‖ + b * ‖g‖ := by
    simpa only [u, v, norm_smul, norm_pointwiseNorm, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb] using norm_add_le u v
  refine (norm_le_mul_add_mul_of_ae (f := u + v) (g := k) zero_le_one hc ?_).trans
    (add_le_add_left ((one_mul _).le.trans hnorm) _)
  filter_upwards [H, Lp.coeFn_add u v, Lp.coeFn_smul a (pointwiseNorm f),
    Lp.coeFn_smul b (pointwiseNorm g), coeFn_pointwiseNorm f, coeFn_pointwiseNorm g]
    with t ht huv hu hv hf hg
  refine ht.trans (add_le_add_left ?_ _)
  simp only [huv, u, v, Pi.add_apply, hu, hv, Pi.smul_apply, hf, hg, smul_eq_mul, one_mul]
  exact Real.le_norm_self _

end MeasureTheory.Lp

namespace LipschitzWith

variable {L : ℝ≥0} {N : X → Y} [IsFiniteMeasure μ]

theorem comp_memLp_of_finite (hN : LipschitzWith L N) {f : Ω → X} (hf : MemLp f p μ) :
    MemLp (fun t => N (f t)) p μ := by
  have hs : LipschitzWith L (fun x => N x - N 0) := by
    simpa only [add_zero] using hN.sub (LipschitzWith.const (N 0))
  simpa only [Function.comp_def, Pi.add_def, sub_add_cancel] using
    (hs.comp_memLp (by simp) hf).add (memLp_const (N 0))

def nemytskii (hN : LipschitzWith L N) (f : Lp X p μ) : Lp Y p μ :=
  (hN.comp_memLp_of_finite (Lp.memLp f)).toLp _

theorem coeFn_nemytskii (hN : LipschitzWith L N) (f : Lp X p μ) :
    hN.nemytskii f =ᵐ[μ] fun t => N (f t) :=
  (hN.comp_memLp_of_finite (Lp.memLp f)).coeFn_toLp

theorem lipschitzWith_nemytskii [Fact (1 ≤ p)] (hN : LipschitzWith L N) :
    LipschitzWith L (hN.nemytskii : Lp X p μ → Lp Y p μ) := by
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [dist_eq_norm, dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (hN.nemytskii f) (hN.nemytskii g), Lp.coeFn_sub f g,
    hN.coeFn_nemytskii f, hN.coeFn_nemytskii g] with t hfg hs hf hg
  simp only [hfg, hs, Pi.sub_apply, hf, hg]
  exact hN.norm_sub_le _ _

theorem norm_sub_nemytskii_le_of_ae [Fact (1 ≤ p)] [NormedSpace ℝ X] [NormedSpace ℝ Z]
    (hN : LipschitzWith L N) (A : X →L[ℝ] Z) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f g : Lp X p μ}
    (h : ∀ᵐ t ∂μ, ‖N (f t) - N (g t)‖ ≤ a * ‖f t - g t‖ + b * ‖A (f t - g t)‖) :
    ‖hN.nemytskii f - hN.nemytskii g‖ ≤ a * ‖f - g‖ + b * ‖A.compLpL p μ (f - g)‖ := by
  apply Lp.norm_le_mul_add_mul_of_ae ha hb
  filter_upwards [h, Lp.coeFn_sub (hN.nemytskii f) (hN.nemytskii g), Lp.coeFn_sub f g,
    hN.coeFn_nemytskii f, hN.coeFn_nemytskii g, A.coeFn_compLpL (f - g)]
    with t ht hfg hs hf hg hA
  simpa only [hfg, hA, hs, Pi.sub_apply, hf, hg] using ht

end LipschitzWith

namespace MeasureTheory

open scoped Topology

section Domination

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {u : ℕ → α → E} {v : ℕ → α → F} {f : α → E} {g : α → F}

/-- A varying Lᵖ majorant gives uniform integrability and tightness together.
Thus convergence a.e. along further subsequences suffices, even on an
infinite measure space. -/
theorem TendstoInLp.of_subseq_ae_of_bound (hu : TendstoInLp p μ u f) (hp : p ≠ ∞)
    (hv : ∀ n, AEStronglyMeasurable (v n) μ) (hg : MemLp g p μ)
    (hle : ∀ n, ∀ᵐ x ∂μ, ‖v n x‖ ≤ ‖u n x‖)
    (ht : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ ms : ℕ → ℕ, ∀ᵐ x ∂μ, Tendsto (fun n => v (ns (ms n)) x) atTop (𝓝 (g x))) :
    TendstoInLp p μ v g := by
  have hp₁ := ‹Fact (1 ≤ p)›.out
  have h := (tendstoInMeasure_iff_tendsto_Lp hp₁ hp hu.memLpSeq hu.memLp).mpr hu.tendsto_eLpNorm
  have hi : UnifIntegrable v p μ := by
    refine tendsto_nhds_bot_mono h.2.1 (Eventually.of_forall fun ε => ?_)
    simp only
    gcongr
    exact eLpNorm_mono_ae (hv i).restrict ((hle i).filter_mono ae_restrict_le)
  have hb : UnifTight v p μ := by
    intro ε hε
    obtain ⟨s, hs, hs', h⟩ := h.2.2.exists_measurableSet_indicator hε.ne'
    refine ⟨s, hs'.ne, fun i => (eLpNorm_mono_ae ((hv i).indicator hs.compl) ?_).trans (h i)⟩
    filter_upwards [hle i] with x hx
    by_cases hx' : x ∈ sᶜ <;> simp only [Set.indicator, hx', ↓reduceIte] <;> simp [hx]
  refine tendstoInLp_iff_tendsto_eLpNorm.mpr
    ⟨fun n => (hu.memLpSeq n).of_le (hv n) (hle n), hg, ?_⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, hms⟩ := ht ns hns
  exact ⟨ms, tendsto_Lp_of_tendsto_ae hp₁ hp (fun _ => hv _) hg (hi.comp _) (hb.comp _) hms⟩

/-- Vitali convergence with a strongly convergent majorant. -/
theorem TendstoInLp.of_ae_of_bound (hu : TendstoInLp p μ u f) (hp : p ≠ ∞)
    (hv : ∀ n, AEStronglyMeasurable (v n) μ) (hg : MemLp g p μ)
    (hle : ∀ n, ∀ᵐ x ∂μ, ‖v n x‖ ≤ ‖u n x‖)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (g x))) :
    TendstoInLp p μ v g :=
  hu.of_subseq_ae_of_bound hp hv hg hle fun _ hns =>
    ⟨id, ht.mono fun _ hx => hx.comp hns⟩

omit [Fact (1 ≤ p)] in
/-- An a.e. limit under a fixed Lᵖ majorant stays in Lᵖ, also at p = ∞. -/
theorem MemLp.of_dominated_limit (hf : MemLp f p μ)
    (hv : ∀ n, AEStronglyMeasurable (v n) μ)
    (hle : ∀ n, ∀ᵐ x ∂μ, ‖v n x‖ ≤ ‖f x‖)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (g x))) :
    MemLp g p μ := by
  refine hf.of_le (aestronglyMeasurable_of_tendsto_ae _ hv ht) ?_
  filter_upwards [ht, ae_all_iff.mpr hle] with x hx h
  exact le_of_tendsto hx.norm (Eventually.of_forall h)

/-- Dominated convergence in every finite Lᵖ with exponent at least one. -/
theorem MemLp.tendstoInLp_of_dominated (hf : MemLp f p μ) (hp : p ≠ ∞)
    (hv : ∀ n, AEStronglyMeasurable (v n) μ)
    (hle : ∀ n, ∀ᵐ x ∂μ, ‖v n x‖ ≤ ‖f x‖)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (g x))) :
    TendstoInLp p μ v g :=
  (TendstoInLp.const hf).of_ae_of_bound hp hv (hf.of_dominated_limit hv hle ht) hle ht

/-- Joint substitution by a continuous function of at most linear growth
preserves strong convergence for finite exponents. -/
theorem TendstoInLp.comp₂_of_norm_le {G : Type*} [NormedAddCommGroup G]
    (hu : TendstoInLp p μ u f) (hv : TendstoInLp p μ v g) (hp : p ≠ ∞)
    {Φ : E → F → G} (hΦ : Continuous (Function.uncurry Φ))
    {a b : ℝ} (hle : ∀ x y, ‖Φ x y‖ ≤ a * ‖x‖ + b * ‖y‖) :
    TendstoInLp p μ (fun n x => Φ (u n x) (v n x)) (fun x => Φ (f x) (g x)) := by
  have hw := (hu.norm.const_smul a).add (hv.norm.const_smul b)
  refine hw.of_subseq_ae_of_bound hp
    (fun n => hΦ.comp_aestronglyMeasurable ((hu.memLpSeq n).aestronglyMeasurable.prodMk
      (hv.memLpSeq n).aestronglyMeasurable))
    (hw.memLp.mono' (hΦ.comp_aestronglyMeasurable
      (hu.memLp.aestronglyMeasurable.prodMk hv.memLp.aestronglyMeasurable))
      (Eventually.of_forall fun x => hle (f x) (g x))) ?_ ?_
  · exact fun n => Eventually.of_forall fun x =>
      (hle (u n x) (v n x)).trans (le_abs_self _)
  intro ns hns
  obtain ⟨ms, hms, h1⟩ := TendstoInMeasure.exists_seq_tendsto_ae
    (f := fun n => u (ns n)) (g := f) (μ := μ)
    (fun ε hε => (hu.tendstoInMeasure ε hε).comp hns)
  obtain ⟨ks, hks, h2⟩ := TendstoInMeasure.exists_seq_tendsto_ae
    (f := fun n => v (ns (ms n))) (g := g) (μ := μ)
    (fun ε hε => (hv.tendstoInMeasure ε hε).comp (hns.comp hms.tendsto_atTop))
  refine ⟨ms ∘ ks, ?_⟩
  filter_upwards [h1, h2] with x hx hy
  exact (hΦ.tendsto _).comp ((hx.comp hks.tendsto_atTop).prodMk_nhds hy)

theorem TendstoInLp.comp_of_norm_le (hu : TendstoInLp p μ u f) (hp : p ≠ ∞)
    {Φ : E → F} (hΦ : Continuous Φ) {a : ℝ} (hle : ∀ x, ‖Φ x‖ ≤ a * ‖x‖) :
    TendstoInLp p μ (fun n x => Φ (u n x)) (fun x => Φ (f x)) :=
  hu.comp₂_of_norm_le hu hp (Φ := fun x _ => Φ x) (hΦ.comp continuous_fst)
    (a := a) (b := 0) (fun x _ => by simpa using hle x)

theorem TendstoInLp.comp_of_norm_le_add [IsFiniteMeasure μ]
    (hu : TendstoInLp p μ u f) (hp : p ≠ ∞) {Φ : E → F} (hΦ : Continuous Φ)
    {a b : ℝ} (hle : ∀ x, ‖Φ x‖ ≤ a * ‖x‖ + b) :
    TendstoInLp p μ (fun n x => Φ (u n x)) (fun x => Φ (f x)) := by
  have hw := (hu.norm.const_smul a).add (TendstoInLp.const (memLp_const (p := p) (μ := μ) b))
  refine hw.of_subseq_ae_of_bound hp
    (fun n => hΦ.comp_aestronglyMeasurable (hu.memLpSeq n).aestronglyMeasurable)
    (hw.memLp.mono' (hΦ.comp_aestronglyMeasurable hu.memLp.aestronglyMeasurable)
      (Eventually.of_forall fun x => hle (f x))) ?_ ?_
  · exact fun n => Eventually.of_forall fun x => (hle (u n x)).trans (le_abs_self _)
  intro ns hns
  obtain ⟨ms, _, ht⟩ := TendstoInMeasure.exists_seq_tendsto_ae
    (f := fun n => u (ns n)) (g := f) (μ := μ)
    (fun ε hε => (hu.tendstoInMeasure ε hε).comp hns)
  exact ⟨ms, ht.mono fun _ hx => (hΦ.tendsto _).comp hx⟩

theorem TendstoInLp.comp_smul_of_bounded [NormedSpace ℝ F] (hu : TendstoInLp p μ u f)
    (hv : TendstoInLp p μ v g) (hp : p ≠ ∞) {Φ : E → ℝ}
    (hΦ : Continuous Φ) {M : ℝ} (hle : ∀ x, |Φ x| ≤ M) :
    TendstoInLp p μ (fun n x => Φ (u n x) • v n x) (fun x => Φ (f x) • g x) :=
  hu.comp₂_of_norm_le hv hp (Φ := fun x y => Φ x • y)
    ((hΦ.comp continuous_fst).smul continuous_snd)
    (a := 0) (b := M) fun x y => by
      rw [norm_smul, Real.norm_eq_abs, zero_mul, zero_add]
      exact mul_le_mul_of_nonneg_right (hle x) (norm_nonneg _)

/-- Restricting a strongly convergent sequence to moving sets preserves its
limit if membership converges away from the zeros of the limiting function.
In particular the defining functions only need to converge in measure. -/
theorem TendstoInLp.indicator_preimage {s : Set F}
    (hu : TendstoInLp p μ u f) (hp : p ≠ ∞) (hv : TendstoInMeasure μ v atTop g)
    (hm : ∀ n, NullMeasurableSet (v n ⁻¹' s) μ) (hg : NullMeasurableSet (g ⁻¹' s) μ)
    (hz : ∀ᵐ x ∂μ, g x ∈ frontier s → f x = 0) :
    TendstoInLp p μ (fun n => (v n ⁻¹' s).indicator (u n)) ((g ⁻¹' s).indicator f) := by
  refine hu.of_subseq_ae_of_bound hp
    (fun n => (hu.memLpSeq n).aestronglyMeasurable.indicator₀ (hm n))
    (hu.memLp.of_le (hu.memLp.aestronglyMeasurable.indicator₀ hg)
      (Eventually.of_forall (norm_indicator_le_norm_self _)))
    (fun n => Eventually.of_forall (norm_indicator_le_norm_self _)) ?_
  intro ns hns
  obtain ⟨ms, hms, ha⟩ := (hu.tendstoInMeasure.comp hns).exists_seq_tendsto_ae
  obtain ⟨ks, hks, hb⟩ := (hv.comp (hns.comp hms.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨ms ∘ ks, ?_⟩
  filter_upwards [ha, hb, hz] with x hx hy hx0
  have ht := hx.comp hks.tendsto_atTop
  by_cases hs : g x ∈ frontier s
  · have he := hx0 hs
    rw [he] at ht
    have hg0 : (g ⁻¹' s).indicator f x = 0 := by simp [Set.indicator, he]
    rw [hg0, tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_indicator_le_norm_self _ _)
      (tendsto_zero_iff_norm_tendsto_zero.mp ht)
  by_cases h : g x ∈ s
  · rw [Set.indicator_of_mem (show x ∈ g ⁻¹' s from h)]
    refine ht.congr' ?_
    filter_upwards [hy (mem_interior_iff_mem_nhds.mp
      ((mem_interior_iff_notMem_frontier h).mpr hs))] with n hn
    exact (Set.indicator_of_mem (show x ∈ v (ns ((ms ∘ ks) n)) ⁻¹' s from hn) _).symm
  · rw [Set.indicator_of_notMem (show x ∉ g ⁻¹' s from h)]
    refine tendsto_const_nhds.congr' ?_
    have hc : g x ∈ interior sᶜ :=
      (mem_interior_iff_notMem_frontier (show g x ∈ sᶜ from h)).mpr (by simpa using hs)
    filter_upwards [hy (mem_interior_iff_mem_nhds.mp hc)] with n hn
    exact (Set.indicator_of_notMem (show x ∉ v (ns ((ms ∘ ks) n)) ⁻¹' s from hn) _).symm

/-- Positive level sets may vary on the zero set of the threshold function. -/
theorem TendstoInLp.indicator_pos {w : ℕ → α → ℝ} {a : α → ℝ}
    (hu : TendstoInLp p μ u f) (hp : p ≠ ∞) (hw : TendstoInMeasure μ w atTop a)
    (hm : ∀ n, AEStronglyMeasurable (w n) μ) (ha : AEStronglyMeasurable a μ)
    (hz : ∀ᵐ x ∂μ, a x = 0 → f x = 0) :
    TendstoInLp p μ (fun n x => if 0 < w n x then u n x else 0)
      (fun x => if 0 < a x then f x else 0) := by
  refine hu.indicator_preimage (s := Set.Ioi 0) hp hw
    (fun n => AEStronglyMeasurable.nullMeasurableSet_lt
      stronglyMeasurable_const.aestronglyMeasurable (hm n))
    (AEStronglyMeasurable.nullMeasurableSet_lt stronglyMeasurable_const.aestronglyMeasurable ha) ?_
  simpa only [frontier_Ioi, Set.mem_singleton_iff] using hz

/-- Squared domination can be used directly for strong convergence in L². -/
theorem Integrable.tendstoInLp_two_of_sq_le {D : α → ℝ} (hD : Integrable D μ)
    (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (hle : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ^ 2 ≤ D x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    TendstoInLp 2 μ u f := by
  have hs : MemLp (fun x => Real.sqrt |D x|) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hD.abs.aestronglyMeasurable)).mpr
    simpa only [Function.comp_apply, Real.sq_sqrt (abs_nonneg _)] using hD.abs
  refine hs.tendstoInLp_of_dominated (by simp) hu (fun n => ?_) ht
  filter_upwards [hle n] with x hx
  exact (Real.le_sqrt_of_sq_le (hx.trans (le_abs_self _))).trans (Real.le_norm_self _)

end Domination

end MeasureTheory

namespace ContinuousLinearMap

open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]
  {A : ℕ → X →L[𝕜] Y} {B : X →L[𝕜] Y} {C : ℝ} [Fact (1 ≤ p)]

/-- A uniformly bounded sequence that converges strongly on the target spaces
also converges strongly on every finite Lᵖ space. -/
theorem tendsto_compLpL_of_bound (hp : p ≠ ∞) (hA : ∀ n x, ‖A n x‖ ≤ C * ‖x‖)
    (h : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (B x))) (f : Lp X p μ) :
    Tendsto (fun n => (A n).compLpL p μ f) atTop (𝓝 (B.compLpL p μ f)) := by
  have he : ∀ᵐ x ∂μ, ∀ n, (A n).compLpL p μ f x = A n (f x) :=
    ae_all_iff.mpr fun n => (A n).coeFn_compLpL f
  have ht : TendstoInLp p μ (fun n => ⇑((A n).compLpL p μ f)) (B.compLpL p μ f) := by
    refine ((Lp.memLp f).norm.const_mul C).tendstoInLp_of_dominated hp
      (fun n => Lp.aestronglyMeasurable _) (fun n => ?_) ?_
    · filter_upwards [he] with x hx
      rw [hx n]
      exact (hA n (f x)).trans (Real.le_norm_self _)
    · filter_upwards [he, B.coeFn_compLpL f] with x hx hB
      rw [hB]
      exact (h (f x)).congr (fun n => (hx n).symm)
  simpa only [Lp.toLp_coeFn] using ht.tendsto_toLp

end ContinuousLinearMap
