/-
Source: https://github.com/YuanheZ/lean-stat-learning-theory
Project credit: https://github.com/optpku/ReasBook
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.UnifTight
public import ReasLib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Lᵖ convergence and convergence in mean

Convergence of functions in `Lᵖ` for `p ≥ 1` is expressed through
convergence of their almost-everywhere classes. It is equivalent to
vanishing `Lᵖ` seminorm of the errors when the functions and the limit
belong to `Lᵖ`. It implies convergence in measure, and limits agree
almost everywhere.

For real-valued sequences and finite `p ≥ 1`, existence of an `Lᵖ`
limit is equivalent to the Cauchy condition and to convergence in
measure to an `Lᵖ` function together with uniform integrability and
uniform tightness in the corresponding exponent. The module also gives
a convergence-in-mean criterion on finite measure spaces using
convergence in measure and uniform integrability.
-/

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

universe u v

@[expose] public section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [NormedAddCommGroup E]

/-- Convergence in Lᵖ can be tested on any choice of representatives, including
when the approximants and the limit are given by different constructions. -/
theorem _root_.Filter.Tendsto.eLpNorm_sub_of_ae_eq
    {ι : Type*} {l : Filter ι} {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ι → Lp E p μ} {v : Lp E p μ} (h : Tendsto u l (𝓝 v))
    {f : ι → Ω → E} {g : Ω → E} (hf : ∀ i, u i =ᵐ[μ] f i) (hg : v =ᵐ[μ] g) :
    Tendsto (fun i => eLpNorm (fun x => f i x - g x) p μ) l (𝓝 0) := by
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' u v).mp h).congr' (Eventually.of_forall fun i => ?_)
  exact eLpNorm_congr_ae ((hf i).sub hg)

/-- A finite domination of measures transfers convergence of seminorms to zero. -/
theorem tendsto_eLpNorm_zero_of_measure_le_smul
    {ι : Type*} {l : Filter ι} {μ ν : Measure Ω} {p : ℝ≥0∞} {c : ℝ≥0∞} {f : ι → Ω → E}
    (h : Tendsto (fun i => eLpNorm (f i) p μ) l (𝓝 0)) (hc : c ≠ ∞) (hν : ν ≤ c • μ) :
    Tendsto (fun i => eLpNorm (f i) p ν) l (𝓝 0) := by
  have ht := ENNReal.Tendsto.const_mul h (a := c ^ (1 / p).toReal)
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc))
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun _ => eLpNorm_le_of_measure_le_smul hν

section Coordinates

variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
  {p q : ℝ≥0∞} [Fact (1 ≤ q)] {μ : Measure Ω}

omit [Fact (1 ≤ q)] in
theorem _root_.PiLp.sum_single_apply [DecidableEq ι] (v : PiLp q V) :
    ∑ i, PiLp.single q i (v i) = v := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_eq_single j]
  · exact PiLp.single_eq_same _ _ _
  · exact fun i hi => PiLp.single_eq_of_ne' _ hi _

theorem AEStronglyMeasurable.of_eval_piLp {g : Ω → PiLp q V}
    (hg : ∀ i, AEStronglyMeasurable (fun x => g x i) μ) : AEStronglyMeasurable g μ := by
  classical
  have hs (i : ι) : Continuous (PiLp.single q i : V i → PiLp q V) := by
    apply (PiLp.continuous_toLp q V).comp
    change Continuous (fun a : V i => (Pi.single i a : ∀ j, V j))
    apply continuous_pi
    intro j
    by_cases hij : i = j
    · subst j
      simpa using! (continuous_id (X := V i))
    simp only [Pi.single_eq_of_ne (Ne.symm hij)]
    exact continuous_const
  have h (i : ι) : AEStronglyMeasurable (fun x => PiLp.single q i (g x i)) μ :=
    (hs i).comp_aestronglyMeasurable (hg i)
  simpa only [PiLp.sum_single_apply] using
    (Finset.aestronglyMeasurable_fun_sum Finset.univ (fun i _ => h i))

theorem eLpNorm_eval_piLp_le (p : ℝ≥0∞) (g : Ω → PiLp q V) (i : ι) :
    eLpNorm (fun x => g x i) p μ ≤ eLpNorm g p μ := by
  by_cases hg : AEStronglyMeasurable g μ
  · exact eLpNorm_mono ((PiLp.continuous_apply q V i).comp_aestronglyMeasurable hg)
      fun x => PiLp.norm_apply_le (g x) i
  · rw [eLpNorm_of_not_aestronglyMeasurable hg]
    exact le_top

/-- Compare a finite product norm with the sum of all component norms. -/
theorem _root_.PiLp.norm_le_sum_norm (v : PiLp q V) : ‖v‖ ≤ ∑ i, ‖v i‖ := by
  classical
  have h := v.sum_single_apply
  simpa only [h, PiLp.norm_single] using
    (norm_sum_le Finset.univ (fun i => PiLp.single q i (v i)))

theorem eLpNorm_piLp_le_sum (hp : 1 ≤ p) {g : Ω → PiLp q V}
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm g p μ ≤ ∑ i, eLpNorm (fun x => g x i) p μ := by
  refine (eLpNorm_mono_real (p := p) (g := ∑ i, fun x => ‖g x i‖) hg
    (fun x => by simpa only [Finset.sum_apply] using (g x).norm_le_sum_norm)).trans
    ((eLpNorm_sum_le hp).trans_eq ?_)
  exact Finset.sum_congr rfl fun i _ =>
    eLpNorm_norm _ ((PiLp.continuous_apply q V i).comp_aestronglyMeasurable hg)

/-- It suffices to check convergence in a finite product on each coordinate. -/
theorem tendsto_eLpNorm_piLp_zero {J : Type*} {l : Filter J} (hp : 1 ≤ p)
    {g : J → Ω → PiLp q V} (hg : ∀ j, AEStronglyMeasurable (g j) μ)
    (h : ∀ i, Tendsto (fun j => eLpNorm (fun x => g j x i) p μ) l (𝓝 0)) :
    Tendsto (fun j => eLpNorm (g j) p μ) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => zero_le) (fun j => eLpNorm_piLp_le_sum hp (hg j))
  simpa using tendsto_finsetSum Finset.univ (fun i _ => h i)

end Coordinates

/-- The square map is continuous from L² to L¹. The estimate also applies before
establishing finiteness of the L² seminorm of the approximating function. -/
theorem eLpNorm_sq_sub_le {f g : Ω → ℝ} {μ : Measure Ω}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => g x ^ 2 - f x ^ 2) 1 μ ≤
      eLpNorm (f - g) 2 μ * (eLpNorm (f - g) 2 μ + (eLpNorm f 2 μ + eLpNorm f 2 μ)) := by
  have heq : (fun x => g x ^ 2 - f x ^ 2) = (g - f) • (g + f) := by
    funext x
    simp [sq_sub_sq, mul_comm]
  rw [heq]
  refine (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (hg.sub hf) (hg.add hf)).trans ?_
  rw [eLpNorm_sub_comm g f, show g + f = (g - f) + (f + f) by abel]
  apply mul_le_mul_right
  refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  rw [eLpNorm_sub_comm g f]
  exact add_le_add_right (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)) _

/-- By Hölder’s inequality, if almost everywhere strongly measurable real functions
converge in the extended L² seminorm to an L² limit, their squares converge in the L¹ seminorm. -/
public theorem tendsto_eLpNorm_sq_sub_of_tendsto_L2
    (f : Ω → ℝ) (g : ℕ → Ω → ℝ) (μ : Measure Ω)
    (hg_meas : ∀ k, AEStronglyMeasurable (g k) μ) (hf_mem : MemLp f 2 μ)
    (h_tend : Tendsto (fun k => eLpNorm (f - g k) 2 μ) atTop (nhds 0)) :
    Tendsto (fun k => eLpNorm (fun x => (g k x)^2 - (f x)^2) (1 : ENNReal) μ) atTop (nhds 0) := by
  have h := ENNReal.Tendsto.mul h_tend
    (Or.inr (by simpa using ENNReal.add_ne_top.mpr ⟨hf_mem.eLpNorm_ne_top, hf_mem.eLpNorm_ne_top⟩))
    (h_tend.add (tendsto_const_nhds (x := eLpNorm f 2 μ + eLpNorm f 2 μ)))
    (Or.inr ENNReal.zero_ne_top)
  rw [zero_mul] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) (fun k => eLpNorm_sq_sub_le hf_mem.aestronglyMeasurable (hg_meas k))

/-- A convergent sequence of upper bounds controls the norm of the limit
in measure. The exponent in the estimate can differ from the one used to
prove convergence. -/
theorem TendstoInMeasure.eLpNorm_le_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    [IsCountablyGenerated l] {μ : Measure Ω} {f : ι → Ω → E} {g : Ω → E}
    {q : ℝ≥0∞} {a : ι → ℝ≥0∞} {b : ℝ≥0∞} (h : TendstoInMeasure μ f l g)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (ha : Tendsto a l (𝓝 b))
    (hle : ∀ᶠ i in l, eLpNorm (f i) q μ ≤ a i) : eLpNorm g q μ ≤ b := by
  by_contra! hlt
  obtain ⟨c, hc, hc'⟩ := exists_between hlt
  exact hc'.not_ge (eLpNorm_le_of_tendstoInMeasure
    ((hle.and (ha.eventually (gt_mem_nhds hc))).mono fun _ hi => hi.1.trans hi.2.le) h hf)

/-- For `1 ≤ p`, a sequence `fₙ : Ω → E` converges to `f` in `L^p(μ)` when each
`fₙ` and `f` belongs to `ℒ^p(μ)` and the associated classes in the canonical space
`MeasureTheory.Lp E p μ` converge. -/
abbrev TendstoInLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure Ω) (fSeq : ℕ → Ω → E)
    (f : Ω → E) : Prop :=
  ∃ h_memLpSeq : ∀ n, MemLp (fSeq n) p μ,
    ∃ h_memLp : MemLp f p μ,
      Tendsto (fun n ↦ (h_memLpSeq n).toLp (fSeq n)) atTop (𝓝 (h_memLp.toLp f))

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure Ω} {fSeq : ℕ → Ω → E} {f : Ω → E}

/-- Every term of a sequence converging in `L^p(μ)` belongs to `ℒ^p(μ)`. -/
theorem TendstoInLp.memLpSeq (h : TendstoInLp p μ fSeq f) :
    ∀ n, MemLp (fSeq n) p μ := by
  rcases h with ⟨h_memLpSeq, -, -⟩
  exact h_memLpSeq

/-- The limit of a sequence converging in `L^p(μ)` belongs to `ℒ^p(μ)`. -/
theorem TendstoInLp.memLp (h : TendstoInLp p μ fSeq f) :
    MemLp f p μ := by
  rcases h with ⟨-, h_memLp, -⟩
  exact h_memLp

/-- If a sequence of functions converges in `L^p(μ)`, its associated classes in `Lp E p μ`
converge to the class of the limit function. -/
theorem TendstoInLp.tendsto_toLp (h : TendstoInLp p μ fSeq f) :
    Tendsto (fun n ↦ (h.memLpSeq n).toLp (fSeq n)) atTop (𝓝 (h.memLp.toLp f)) := by
  rcases h with ⟨h_memLpSeq, h_memLp, h_tendsto⟩
  simpa using h_tendsto

/-- Forgetting the quotient representatives preserves convergence in Lᵖ. -/
theorem _root_.Filter.Tendsto.tendstoInLp {u : ℕ → Lp E p μ} {v : Lp E p μ}
    (h : Tendsto u atTop (𝓝 v)) :
    TendstoInLp p μ (fun n => ⇑(u n)) v :=
  ⟨fun n => Lp.memLp _, Lp.memLp _, by simpa only [Lp.toLp_coeFn] using h⟩

/-- Every strictly increasing subsequence of a sequence converging in `L^p(μ)`
converges in `L^p(μ)` to the same limit. -/
theorem TendstoInLp.subsequence (h : TendstoInLp p μ fSeq f) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : TendstoInLp p μ (fun n ↦ fSeq (φ n)) f :=
  ⟨fun n ↦ h.memLpSeq (φ n), h.memLp, h.tendsto_toLp.comp hφ.tendsto_atTop⟩

/-- If a sequence of functions converges in `L^p(μ)` to `f`, the `eLpNorm` of its pointwise
difference from `f` tends to zero. -/
theorem TendstoInLp.tendsto_eLpNorm (h : TendstoInLp p μ fSeq f) :
    Tendsto (fun n ↦ eLpNorm (fSeq n - f) p μ) atTop (𝓝 0) := by
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fSeq h.memLpSeq f h.memLp).1 h.tendsto_toLp

/-- A sequence converges in `L^p(μ)` to `f` if and only if every term and `f` belong to
`ℒ^p(μ)` and the `eLpNorm` of the pointwise difference from `f` tends to zero. -/
theorem tendstoInLp_iff_tendsto_eLpNorm :
    TendstoInLp p μ fSeq f ↔
      (∀ n, MemLp (fSeq n) p μ) ∧
        MemLp f p μ ∧
        Tendsto (fun n ↦ eLpNorm (fSeq n - f) p μ) atTop (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ⟨h.memLpSeq, h.memLp, h.tendsto_eLpNorm⟩
  · rcases h with ⟨h_memLpSeq, h_memLp, h_tendsto⟩
    refine ⟨h_memLpSeq, h_memLp, ?_⟩
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fSeq h_memLpSeq f h_memLp).2 h_tendsto

/-- Convergence of the seminorms themselves, including the essential supremum. -/
theorem TendstoInLp.tendsto_eLpNorm_self (h : TendstoInLp p μ fSeq f) :
    Tendsto (fun n => eLpNorm (fSeq n) p μ) atTop (𝓝 (eLpNorm f p μ)) := by
  simpa only [Lp.enorm_toLp] using h.tendsto_toLp.enorm

theorem TendstoInLp.sub {gSeq : ℕ → Ω → E} {g : Ω → E}
    (h : TendstoInLp p μ fSeq f) (k : TendstoInLp p μ gSeq g) :
    TendstoInLp p μ (fun n => fSeq n - gSeq n) (f - g) :=
  ⟨fun n => (h.memLpSeq n).sub (k.memLpSeq n), h.memLp.sub k.memLp,
    h.tendsto_toLp.sub k.tendsto_toLp⟩

theorem TendstoInLp.add {gSeq : ℕ → Ω → E} {g : Ω → E}
    (h : TendstoInLp p μ fSeq f) (k : TendstoInLp p μ gSeq g) :
    TendstoInLp p μ (fun n => fSeq n + gSeq n) (f + g) :=
  ⟨fun n => (h.memLpSeq n).add (k.memLpSeq n), h.memLp.add k.memLp,
    h.tendsto_toLp.add k.tendsto_toLp⟩

theorem TendstoInLp.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (h : TendstoInLp p μ fSeq f) (c : 𝕜) :
    TendstoInLp p μ (fun n => c • fSeq n) (c • f) :=
  ⟨fun n => (h.memLpSeq n).const_smul c, h.memLp.const_smul c,
    h.tendsto_toLp.const_smul c⟩

theorem TendstoInLp.mono_measure_le_smul (h : TendstoInLp p μ fSeq f)
    {ν : Measure Ω} {c : ℝ≥0∞} (hc : c ≠ ∞) (hν : ν ≤ c • μ) :
    TendstoInLp p ν fSeq f :=
  tendstoInLp_iff_tendsto_eLpNorm.mpr
    ⟨fun n => ((h.memLpSeq n).smul_measure hc).mono_measure hν,
      (h.memLp.smul_measure hc).mono_measure hν,
      tendsto_eLpNorm_zero_of_measure_le_smul h.tendsto_eLpNorm hc hν⟩

theorem TendstoInLp.mono_measure (h : TendstoInLp p μ fSeq f)
    {ν : Measure Ω} (hν : ν ≤ μ) : TendstoInLp p ν fSeq f :=
  h.mono_measure_le_smul ENNReal.one_ne_top (by simpa using hν)

/-- Pull back an Lᵖ limit along a map whose pushforward measure is dominated
by a finite multiple of the measure on the target. -/
theorem TendstoInLp.comp_of_map_le_smul {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {φ : Y → Ω} {c : ℝ≥0∞}
    (h : TendstoInLp p μ fSeq f) (hφ : AEMeasurable φ ν) (hc : c ≠ ∞)
    (hν : ν.map φ ≤ c • μ) :
    TendstoInLp p ν (fun n => fSeq n ∘ φ) (f ∘ φ) := by
  have h' := h.mono_measure_le_smul hc hν
  refine tendstoInLp_iff_tendsto_eLpNorm.mpr
    ⟨fun n => (h'.memLpSeq n).comp_of_map hφ, h'.memLp.comp_of_map hφ, ?_⟩
  exact h'.tendsto_eLpNorm.congr' (Eventually.of_forall fun n =>
    eLpNorm_map_measure (f := φ) (g := fSeq n - f) ((h'.memLpSeq n).sub h'.memLp).aestronglyMeasurable hφ)

theorem TendstoInLp.comp_measurePreserving {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {φ : Y → Ω} (h : TendstoInLp p μ fSeq f)
    (hφ : MeasurePreserving φ ν μ) :
    TendstoInLp p ν (fun n => fSeq n ∘ φ) (f ∘ φ) :=
  h.comp_of_map_le_smul hφ.aemeasurable ENNReal.one_ne_top (by rw [hφ.map_eq, one_smul])

theorem TendstoInLp.congr {gSeq : ℕ → Ω → E} {g : Ω → E}
    (h : TendstoInLp p μ fSeq f) (hseq : ∀ n, fSeq n =ᵐ[μ] gSeq n)
    (he : f =ᵐ[μ] g) : TendstoInLp p μ gSeq g := by
  refine tendstoInLp_iff_tendsto_eLpNorm.mpr
    ⟨fun n => (h.memLpSeq n).ae_eq (hseq n), h.memLp.ae_eq he, ?_⟩
  exact h.tendsto_eLpNorm.congr' (Eventually.of_forall fun n =>
    eLpNorm_congr_ae ((hseq n).sub he))

theorem TendstoInLp.indicator {s : Set Ω} (h : TendstoInLp p (μ.restrict s) fSeq f)
    (hs : NullMeasurableSet s μ) :
    TendstoInLp p μ (fun n => s.indicator (fSeq n)) (s.indicator f) := by
  refine tendstoInLp_iff_tendsto_eLpNorm.mpr
    ⟨fun n => (memLp_indicator_iff_restrict hs).mpr (h.memLpSeq n),
      (memLp_indicator_iff_restrict hs).mpr h.memLp, ?_⟩
  refine h.tendsto_eLpNorm.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← Set.indicator_sub', eLpNorm_indicator_eq_eLpNorm_restrict hs]

theorem TendstoInLp.zeroExtend {s : Set Ω} (h : TendstoInLp p (μ.restrict s) fSeq f)
    (hs : NullMeasurableSet s μ) (hsub : ∀ n, Function.support (fSeq n) ⊆ s) :
    TendstoInLp p μ fSeq (s.indicator f) := by
  have he (n : ℕ) : s.indicator (fSeq n) = fSeq n :=
    Set.indicator_eq_self.mpr (hsub n)
  simpa only [he] using h.indicator hs

theorem TendstoInLp.eval_piLp {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {u : ℕ → Ω → PiLp q V} {v : Ω → PiLp q V}
    (h : TendstoInLp p μ u v) (i : ι) :
    TendstoInLp p μ (fun n x => u n x i) (fun x => v x i) := by
  exact tendstoInLp_iff_tendsto_eLpNorm.mpr
    ⟨fun n => (h.memLpSeq n).eval_piLp i, h.memLp.eval_piLp i,
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.tendsto_eLpNorm
        (fun _ => zero_le) (fun n => eLpNorm_mono
          (((h.memLpSeq n).eval_piLp i).sub (h.memLp.eval_piLp i)).aestronglyMeasurable
            fun x => PiLp.norm_apply_le (u n x - v x) i)⟩

theorem TendstoInLp.norm (h : TendstoInLp p μ fSeq f) :
    TendstoInLp p μ (fun n x => ‖fSeq n x‖) (fun x => ‖f x‖) :=
  tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨fun n => (h.memLpSeq n).norm, h.memLp.norm,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.tendsto_eLpNorm
      (fun _ => zero_le) fun n => eLpNorm_mono
        (((h.memLpSeq n).norm.sub h.memLp.norm).aestronglyMeasurable)
        (fun x => by simpa only [Pi.sub_apply, Real.norm_eq_abs] using
          abs_norm_sub_norm_le (fSeq n x) (f x))⟩

theorem TendstoInLp.of_eval_piLp {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {u : ℕ → Ω → PiLp q V} {v : Ω → PiLp q V}
    (h : ∀ i, TendstoInLp p μ (fun n x => u n x i) (fun x => v x i)) :
    TendstoInLp p μ u v := by
  have hu : ∀ n, MemLp (u n) p μ := fun n => MemLp.of_eval_piLp fun i => (h i).memLpSeq n
  have hv : MemLp v p μ := MemLp.of_eval_piLp fun i => (h i).memLp
  exact tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨hu, hv, tendsto_eLpNorm_piLp_zero
    (Fact.out : 1 ≤ p) (fun n => ((hu n).sub hv).aestronglyMeasurable) fun i => (h i).tendsto_eLpNorm⟩

theorem TendstoInLp.const (hf : MemLp f p μ) :
    TendstoInLp p μ (fun _ => f) f :=
  ⟨fun _ => hf, hf, tendsto_const_nhds⟩

theorem TendstoInLp.of_tendsto_eLpNorm_sub (hf : MemLp f p μ)
    (hs : ∀ n, MemLp (fSeq n - f) p μ)
    (h : Tendsto (fun n => eLpNorm (fSeq n - f) p μ) atTop (𝓝 0)) :
    TendstoInLp p μ fSeq f := by
  refine tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨fun n => ?_, hf, h⟩
  simpa only [sub_add_cancel] using (hs n).add hf

/-- Joint continuity of a bilinear map at any triple of Hölder exponents. -/
theorem TendstoInLp.bilinear [NormedSpace ℝ E]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)] [ENNReal.HolderTriple p q r]
    {gSeq : ℕ → Ω → F} {g : Ω → F} (h : TendstoInLp p μ fSeq f)
    (k : TendstoInLp q μ gSeq g) (B : E →L[ℝ] F →L[ℝ] G) :
    TendstoInLp r μ (fun n x => B (fSeq n x) (gSeq n x)) (fun x => B (f x) (g x)) := by
  have he {u : Ω → E} {v : Ω → F} (hu : MemLp u p μ) (hv : MemLp v q μ) :
      B.holderL μ p q r (hu.toLp u) (hv.toLp v) =ᵐ[μ] fun x => B (u x) (v x) := by
    refine (B.coeFn_holder (r := r) (hu.toLp u) (hv.toLp v)).trans ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have hc : Continuous (fun z : Lp E p μ × Lp F q μ => B.holderL μ p q r z.1 z.2) :=
    ((B.holderL μ p q r).continuous.comp continuous_fst).clm_apply continuous_snd
  exact tendstoInLp_iff_tendsto_eLpNorm.mpr
    ⟨fun n => B.memLp_of_bilin r (h.memLpSeq n) (k.memLpSeq n), B.memLp_of_bilin r h.memLp k.memLp,
      ((hc.tendsto _).comp (h.tendsto_toLp.prodMk_nhds k.tendsto_toLp)).eLpNorm_sub_of_ae_eq
        (fun n => he (h.memLpSeq n) (k.memLpSeq n)) (he h.memLp k.memLp)⟩

theorem TendstoInLp.mul {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [ENNReal.HolderTriple p q r] {u v : ℕ → Ω → ℝ} {a b : Ω → ℝ}
    (h : TendstoInLp p μ u a) (k : TendstoInLp q μ v b) :
    TendstoInLp r μ (fun n x => u n x * v n x) (fun x => a x * b x) :=
  h.bilinear k (ContinuousLinearMap.mul ℝ ℝ)

/-- A continuous bilinear form passes through a pair of Lᵖ limits with
conjugate exponents, including the endpoint pair 1 and ∞. -/
theorem TendstoInLp.integral_bilinear [NormedSpace ℝ E]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q] {gSeq : ℕ → Ω → F} {g : Ω → F}
    (h : TendstoInLp p μ fSeq f) (k : TendstoInLp q μ gSeq g)
    (B : E →L[ℝ] F →L[ℝ] G) :
    Tendsto (fun n => ∫ x, B (fSeq n x) (gSeq n x) ∂μ) atTop (𝓝 (∫ x, B (f x) (g x) ∂μ)) := by
  have he {u : Ω → E} {v : Ω → F} (hu : MemLp u p μ) (hv : MemLp v q μ) :
      B.lpPairing μ p q (hu.toLp u) (hv.toLp v) = ∫ x, B (u x) (v x) ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have hc : Continuous (fun z : Lp E p μ × Lp F q μ => B.lpPairing μ p q z.1 z.2) :=
    ((B.lpPairing μ p q).continuous.comp continuous_fst).clm_apply continuous_snd
  simpa only [Function.comp_def, he] using
    (hc.tendsto _).comp (h.tendsto_toLp.prodMk_nhds k.tendsto_toLp)

theorem TendstoInLp.integral_mul {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]
    {u v : ℕ → Ω → ℝ} {a b : Ω → ℝ}
    (h : TendstoInLp p μ u a) (k : TendstoInLp q μ v b) :
    Tendsto (fun n => ∫ x, u n x * v n x ∂μ) atTop (𝓝 (∫ x, a x * b x ∂μ)) :=
  h.integral_bilinear k (ContinuousLinearMap.mul ℝ ℝ)

theorem TendstoInLp.integral_sq {u : ℕ → Ω → ℝ} {a : Ω → ℝ}
    (h : TendstoInLp 2 μ u a) :
    Tendsto (fun n => ∫ x, u n x ^ 2 ∂μ) atTop (𝓝 (∫ x, a x ^ 2 ∂μ)) := by
  simpa only [sq] using h.integral_mul h

theorem TendstoInLp.integral_norm_sq (h : TendstoInLp 2 μ fSeq f) :
    Tendsto (fun n => ∫ x, ‖fSeq n x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖f x‖ ^ 2 ∂μ)) :=
  h.norm.integral_sq

/-- For `1 ≤ p`, convergence in `L^p(μ)` implies convergence in measure to the same limit. -/
theorem TendstoInLp.tendstoInMeasure (h : TendstoInLp p μ fSeq f) :
    TendstoInMeasure μ fSeq atTop f := by
  have hp_ne_zero : p ≠ 0 := (lt_of_lt_of_le zero_lt_one ‹Fact (1 ≤ p)›.out).ne'
  exact tendstoInMeasure_of_tendsto_eLpNorm hp_ne_zero h.tendsto_eLpNorm


/-- If the approximants are in Lᵖ, vanishing error gives membership of the
limit as well as strong convergence. -/
theorem TendstoInLp.of_tendsto_eLpNorm (hs : ∀ n, MemLp (fSeq n) p μ)
    (ht : Tendsto (fun n => eLpNorm (fSeq n - f) p μ) atTop (𝓝 0)) :
    TendstoInLp p μ fSeq f := by
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have he : MemLp (fSeq n - f) p μ := hn
  exact tendstoInLp_iff_tendsto_eLpNorm.mpr
    ⟨hs, by simpa only [sub_sub_cancel] using (hs n).sub he, ht⟩

/-- A continuous embedding estimate on approximants extends to their Lᵖ
limits, with no change of constant. -/
theorem TendstoInLp.eLpNorm_le_mul_of_le {F : Type*} [NormedAddCommGroup F]
    {ν : Measure Ω} {v : ℕ → Ω → F} {g : Ω → F} {r q : ℝ≥0∞} [Fact (1 ≤ r)]
    {C : ℝ≥0∞} (h : TendstoInLp p μ fSeq f) (k : TendstoInLp r ν v g)
    (hc : C ≠ ∞) (hle : ∀ᶠ n in atTop, eLpNorm (fSeq n) q μ ≤ C * eLpNorm (v n) r ν) :
    eLpNorm f q μ ≤ C * eLpNorm g r ν :=
  h.tendstoInMeasure.eLpNorm_le_of_tendsto (fun n => (h.memLpSeq n).aestronglyMeasurable)
    (ENNReal.Tendsto.const_mul k.tendsto_eLpNorm_self (Or.inr hc)) hle


/-- Lift the Cauchy criterion to arbitrary representatives. -/
theorem cauchySeq_toLp_iff_tendsto_eLpNorm (hs : ∀ n, MemLp (fSeq n) p μ) :
    CauchySeq (fun n => (hs n).toLp (fSeq n)) ↔
      Tendsto (fun n : ℕ × ℕ => eLpNorm (fSeq n.1 - fSeq n.2) p μ) atTop (𝓝 0) := by
  rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
  apply tendsto_congr
  intro n
  exact eLpNorm_congr_ae ((hs n.1).coeFn_toLp.sub (hs n.2).coeFn_toLp)

theorem TendstoInLp.tendsto_eLpNorm_sub_pair (h : TendstoInLp p μ fSeq f) :
    Tendsto (fun n : ℕ × ℕ => eLpNorm (fSeq n.1 - fSeq n.2) p μ) atTop (𝓝 0) :=
  (cauchySeq_toLp_iff_tendsto_eLpNorm h.memLpSeq).mp h.tendsto_toLp.cauchySeq

theorem TendstoInLp.exists_eLpNorm_le (h : TendstoInLp p μ fSeq f) :
    ∃ C : NNReal, ∀ n, eLpNorm (fSeq n) p μ ≤ C := by
  obtain ⟨C, hC⟩ := h.tendsto_toLp.nnnorm.bddAbove_range
  refine ⟨C, fun n => ?_⟩
  rw [← Lp.enorm_toLp (h.memLpSeq n), enorm_eq_nnnorm]
  exact ENNReal.coe_le_coe.mpr (hC (Set.mem_range_self n))

theorem TendstoInLp.uniformIntegrable (h : TendstoInLp p μ fSeq f) (hp : p ≠ ∞) :
    UniformIntegrable fSeq p μ :=
  ⟨unifIntegrable_of_tendsto_Lp ‹Fact (1 ≤ p)›.out hp h.memLpSeq h.memLp h.tendsto_eLpNorm,
    h.exists_eLpNorm_le⟩

/-- Completeness for sequences of representatives with values in any Banach space. -/
theorem exists_tendstoInLp_iff_cauchySeq [CompleteSpace E]
    (fSeq : ℕ → Ω → E) (h_memLp : ∀ n, MemLp (fSeq n) p μ) :
    (∃ f : Ω → E, TendstoInLp p μ fSeq f) ↔
      CauchySeq (fun n => (h_memLp n).toLp (fSeq n)) := by
  constructor
  · rintro ⟨f, h⟩
    exact h.tendsto_toLp.cauchySeq
  · intro h
    obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete h
    refine ⟨F, h_memLp, Lp.memLp F, ?_⟩
    simpa only [Lp.toLp_coeFn] using hF

theorem exists_tendstoInLp_of_cauchy_eLpNorm [CompleteSpace E]
    (hs : ∀ n, MemLp (fSeq n) p μ)
    (h : Tendsto (fun n : ℕ × ℕ => eLpNorm (fSeq n.1 - fSeq n.2) p μ) atTop (𝓝 0)) :
    ∃ g, TendstoInLp p μ fSeq g :=
  (exists_tendstoInLp_iff_cauchySeq fSeq hs).mpr
    ((cauchySeq_toLp_iff_tendsto_eLpNorm hs).mpr h)

end

variable {Ω : Type u} [MeasurableSpace Ω]

/-- For a nonzero exponent `p`, if each `f n` and `g` are almost everywhere strongly
measurable and the extended `Lᵖ(μ)` seminorm of `f n - g` tends to zero, there is a
strictly increasing subsequence along which `f n` converges pointwise to `g`
`μ`-almost everywhere. -/
@[deprecated_arg hf _hf (since := "2026-12-15"),
  deprecated_arg hg _hg (since := "2026-12-15")]
public theorem exists_seq_tendsto_ae_of_tendsto_eLpNorm
    {E : Type v} [NormedAddCommGroup E] {μ : Measure Ω} {p : ℝ≥0∞}
    {f : ℕ → Ω → E} {g : Ω → E} (hp : p ≠ 0)
    (_hf : ∀ n, AEStronglyMeasurable (f n) μ) (_hg : AEStronglyMeasurable g μ)
    (hfg : Tendsto (fun n ↦ eLpNorm (f n - g) p μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂μ, Tendsto (fun i ↦ f (ns i) x) atTop (𝓝 (g x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm hp hfg).exists_seq_tendsto_ae

/-- For `1 ≤ p < ∞`, the following are equivalent for a sequence of real-valued `L^p(μ)`
functions: it has a limit in `L^p(μ)`, its associated sequence in `Lp ℝ p μ` is Cauchy, and it
converges in measure to an `L^p(μ)` function and satisfies `UnifIntegrable` and `UnifTight`.
The last criterion is the Vitali convergence criterion for an arbitrary measure `μ`. -/
public theorem tfae_tendstoInLp_cauchySeq_tendstoInMeasure {μ : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (fSeq : ℕ → Ω → ℝ) (h_memLp : ∀ n, MemLp (fSeq n) p μ) (hp_top : p ≠ ∞) :
    List.TFAE
      [ ∃ f : Ω → ℝ, TendstoInLp p μ fSeq f
      , CauchySeq (fun n ↦ (h_memLp n).toLp (fSeq n))
      , ∃ f : Ω → ℝ, MemLp f p μ ∧ TendstoInMeasure μ fSeq atTop f ∧
          UnifIntegrable fSeq p μ ∧ UnifTight fSeq p μ
      ] := by
  tfae_have 1 ↔ 2 := exists_tendstoInLp_iff_cauchySeq fSeq h_memLp
  tfae_have 1 → 3 := by
    rintro ⟨f, h_tendsto⟩
    exact ⟨f, h_tendsto.memLp, (tendstoInMeasure_iff_tendsto_Lp ‹Fact (1 ≤ p)›.out hp_top
      h_tendsto.memLpSeq h_tendsto.memLp).2 h_tendsto.tendsto_eLpNorm⟩
  tfae_have 3 → 1 := by
    rintro ⟨f, hf_memLp, h_meas, h_ui, h_tight⟩
    exact ⟨f, tendstoInLp_iff_tendsto_eLpNorm.2
      ⟨h_memLp, hf_memLp, (tendstoInMeasure_iff_tendsto_Lp ‹Fact (1 ≤ p)›.out hp_top
        h_memLp hf_memLp).1 ⟨h_meas, h_ui, h_tight⟩⟩⟩
  tfae_finish

/-- Two limits in measure agree wherever the first measure is absolutely
continuous with respect to the second. The measures need not be finite. -/
public theorem TendstoInMeasure.ae_eq_of_ae_le
    {Y ι : Type*} [EMetricSpace Y] {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {μ ν : Measure Ω} {u : ι → Ω → Y} {f g : Ω → Y}
    (hf : TendstoInMeasure μ u l f) (hg : TendstoInMeasure ν u l g)
    (hμ : ae μ ≤ ae ν) : f =ᵐ[μ] g := by
  obtain ⟨i, hi, hi'⟩ := hf.exists_seq_tendsto_ae'
  obtain ⟨j, hj, hj'⟩ := (hg.comp hi).exists_seq_tendsto_ae'
  filter_upwards [hi', hj'.filter_mono hμ] with x hx hy
  exact tendsto_nhds_unique (hx.comp hj) hy

variable {E : Type v} [NormedAddCommGroup E]

/-- For `1 ≤ p`, if a sequence converges in `L^p(μ)` to `f` and in measure to `g`,
then the two limits agree `μ`-almost everywhere by uniqueness of limits in measure. -/
public theorem TendstoInLp.ae_eq_of_tendstoInMeasure {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {fSeq : ℕ → Ω → E} {f g : Ω → E}
    (h_tendsto_lp : TendstoInLp p μ fSeq f) (h_tendsto_measure : TendstoInMeasure μ fSeq atTop g) :
    f =ᵐ[μ] g :=
  tendstoInMeasure_ae_unique h_tendsto_lp.tendstoInMeasure h_tendsto_measure

/-- For `1 ≤ p`, two `L^p(μ)` limits of the same sequence agree
`μ`-almost everywhere. -/
public theorem TendstoInLp.ae_eq {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {fSeq : ℕ → Ω → E} {f g : Ω → E}
    (h_tendsto_f : TendstoInLp p μ fSeq f) (h_tendsto_g : TendstoInLp p μ fSeq g) :
    f =ᵐ[μ] g :=
  h_tendsto_f.ae_eq_of_tendstoInMeasure h_tendsto_g.tendstoInMeasure

variable (μ : Measure Ω) (fSeq : ℕ → Ω → E) (f : Ω → E)

/-- A sequence `fₙ : Ω → E` converges in mean to `f` with respect to `μ`
exactly when the corresponding elements of the canonical `L¹(μ)` space converge to the class of
`f`; equivalently, every term and the limit are integrable and the `L¹`-seminorm errors
`eLpNorm (fₙ - f) 1 μ` tend to `0`. -/
public abbrev TendstoInMean : Prop :=
  TendstoInLp 1 μ fSeq f

/-- Every term of a sequence that converges in mean belongs to `L¹(μ)`. -/
public theorem TendstoInMean.memLpSeq {μ : Measure Ω} {fSeq : ℕ → Ω → E} {f : Ω → E}
    (h : TendstoInMean μ fSeq f) :
    ∀ n, MemLp (fSeq n) 1 μ := by
  exact TendstoInLp.memLpSeq h

/-- The limit of a sequence that converges in mean belongs to `L¹(μ)`. -/
public theorem TendstoInMean.memLp {μ : Measure Ω} {fSeq : ℕ → Ω → E} {f : Ω → E}
    (h : TendstoInMean μ fSeq f) :
    MemLp f 1 μ := by
  exact TendstoInLp.memLp h

/-- If a sequence converges in mean to `f`, its canonical `L¹(μ)` classes converge to
the class of `f` in `MeasureTheory.Lp`. -/
public theorem TendstoInMean.tendsto_toLp {μ : Measure Ω} {fSeq : ℕ → Ω → E} {f : Ω → E}
    (h : TendstoInMean μ fSeq f) :
    Tendsto (fun n ↦ (h.memLpSeq n).toLp (fSeq n)) atTop (𝓝 (h.memLp.toLp f)) := by
  exact TendstoInLp.tendsto_toLp h

/-- Every term of a sequence that converges in mean is integrable with respect to `μ`. -/
public theorem TendstoInMean.integrableSeq {μ : Measure Ω} {fSeq : ℕ → Ω → E} {f : Ω → E}
    (h : TendstoInMean μ fSeq f) :
    ∀ n, Integrable (fSeq n) μ := fun n ↦ memLp_one_iff_integrable.mp (h.memLpSeq n)

/-- The limit of a sequence that converges in mean is integrable with respect to `μ`. -/
public theorem TendstoInMean.integrable {μ : Measure Ω} {fSeq : ℕ → Ω → E} {f : Ω → E}
    (h : TendstoInMean μ fSeq f) :
    Integrable f μ :=
  memLp_one_iff_integrable.mp h.memLp

/-- For a sequence converging in mean to `f`, the `L¹`-seminorm errors
`eLpNorm (fSeq n - f) 1 μ` tend to zero. -/
public theorem TendstoInMean.tendsto_eLpNorm {μ : Measure Ω} {fSeq : ℕ → Ω → E} {f : Ω → E}
    (h : TendstoInMean μ fSeq f) :
    Tendsto (fun n ↦ eLpNorm (fSeq n - f) 1 μ) atTop (𝓝 0) := by
  exact TendstoInLp.tendsto_eLpNorm h

/-- A sequence converges in mean to `f` if and only if each term and `f` are
integrable with respect to `μ` and the `L¹`-seminorm errors tend to zero. -/
public theorem tendstoInMean_iff {μ : Measure Ω} {fSeq : ℕ → Ω → E} {f : Ω → E} :
    TendstoInMean μ fSeq f ↔
      (∀ n, Integrable (fSeq n) μ) ∧
        Integrable f μ ∧
        Tendsto (fun n ↦ eLpNorm (fSeq n - f) 1 μ) atTop (𝓝 0) := by
  simpa only [memLp_one_iff_integrable] using
    (tendstoInLp_iff_tendsto_eLpNorm (p := 1) (μ := μ) (fSeq := fSeq) (f := f))

/-- Limits in mean are unique almost everywhere. -/
public theorem TendstoInMean.ae_eq {μ : Measure Ω} {fSeq : ℕ → Ω → E} {f g : Ω → E}
    (h_f : TendstoInMean μ fSeq f) (h_g : TendstoInMean μ fSeq g) : f =ᵐ[μ] g := by
  exact TendstoInLp.ae_eq h_f h_g

/-- If a sequence converges in mean with respect to `μ` to both `f` and `g`, their canonical
images in `L¹(μ)` coincide. Both limits are integrable by convergence in mean. -/
public theorem TendstoInMean.toL1_eq {μ : Measure Ω} {fSeq : ℕ → Ω → E} {f g : Ω → E}
    (h_f : TendstoInMean μ fSeq f) (h_g : TendstoInMean μ fSeq g) :
    h_f.integrable.toL1 f = h_g.integrable.toL1 g :=
  (Integrable.toL1_eq_toL1_iff f g h_f.integrable h_g.integrable).mpr (h_f.ae_eq h_g)

/-- Convergence in mean implies convergence in measure to the same limit. -/
public theorem TendstoInMean.tendstoInMeasure
    {μ : Measure Ω} {fSeq : ℕ → Ω → E} {f : Ω → E}
    (h : TendstoInMean μ fSeq f) : TendstoInMeasure μ fSeq atTop f :=
  TendstoInLp.tendstoInMeasure h

/-- Mean (`L¹`) convergence implies convergence in measure to the same limit on every
restriction `μ.restrict A` with `μ A < ∞`. -/
public theorem tendstoInMeasureOnFiniteMeasureSets_of_mean
    (μ : Measure Ω) {fSeq : ℕ → Ω → E} {f : Ω → E}
    (h_mean : TendstoInMean μ fSeq f) :
    TendstoInMeasureOnFiniteMeasureSets μ fSeq f := by
  intro A _hA_fin
  exact h_mean.tendstoInMeasure.mono_measure (Measure.restrict_le_self (s := A))

/-- For a sequence of almost everywhere strongly measurable functions into a normed additive
commutative group with its Borel measurable space, either mean convergence or almost-everywhere
convergence to `f` implies convergence to `f` in measure on every finite-measure restriction. -/
public theorem tendstoInMeasureOnFiniteMeasureSets_of_mean_or_ae
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) {fSeq : ℕ → Ω → E} {f : Ω → E}
    (h_meas : ∀ n, AEStronglyMeasurable (fSeq n) μ)
    (h : TendstoInMean μ fSeq f ∨
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω))) :
    TendstoInMeasureOnFiniteMeasureSets μ fSeq f :=
  h.elim (tendstoInMeasureOnFiniteMeasureSets_of_mean μ)
    (tendstoInMeasureOnFiniteMeasureSets_of_tendsto_ae μ h_meas)

section

variable {μ : Measure Ω}

/-- A sequence of integrable real-valued functions whose pairwise `L¹(μ)`-seminorm
differences tend to zero as both indices tend to infinity has a limit in mean. -/
public theorem exists_tendstoInMean_of_cauchy_eLpNorm (fSeq : ℕ → Ω → ℝ)
    (h_memL1 : ∀ n, Integrable (fSeq n) μ)
    (h_cauchy :
      Tendsto (fun n : ℕ × ℕ ↦ eLpNorm (fSeq n.1 - fSeq n.2) 1 μ) atTop (𝓝 0)) :
    ∃ f : Ω → ℝ, TendstoInMean μ fSeq f := by
  exact exists_tendstoInLp_of_cauchy_eLpNorm
    (fun n => memLp_one_iff_integrable.mpr (h_memL1 n)) h_cauchy

/-- On a finite measure space, the following are equivalent for a sequence of integrable
real-valued functions: convergence in mean to some limit, the pairwise `L¹(μ)`-seminorm Cauchy
condition, and convergence in measure to some limit together with uniform integrability
(including a.e. strong measurability and a uniform `L¹(μ)` seminorm bound). -/
public theorem tfae_tendstoInMean_cauchy_tendstoInMeasure
    [IsFiniteMeasure μ] (fSeq : ℕ → Ω → ℝ) (h_memL1 : ∀ n, Integrable (fSeq n) μ) :
    List.TFAE
      [ ∃ f : Ω → ℝ, TendstoInMean μ fSeq f
      , Tendsto (fun n : ℕ × ℕ ↦ eLpNorm (fSeq n.1 - fSeq n.2) 1 μ) atTop (𝓝 0)
      , ∃ f : Ω → ℝ, TendstoInMeasure μ fSeq atTop f ∧ UniformIntegrable fSeq 1 μ
      ] := by
  tfae_have 1 → 2 := by
    rintro ⟨f, h_mean⟩
    exact TendstoInLp.tendsto_eLpNorm_sub_pair h_mean
  tfae_have 2 → 1 := by
    intro h_cauchy
    exact exists_tendstoInMean_of_cauchy_eLpNorm fSeq h_memL1 h_cauchy
  tfae_have 1 → 3 := by
    rintro ⟨f, h_mean⟩
    exact ⟨f, h_mean.tendstoInMeasure, TendstoInLp.uniformIntegrable h_mean ENNReal.one_ne_top⟩
  tfae_have 3 → 1 := by
    rintro ⟨f, h_tendsto_measure, h_uniform⟩
    have hf_integrable : Integrable f μ :=
      h_uniform.integrable_of_tendstoInMeasure h_tendsto_measure
    have h_tendsto_L1 :
        Tendsto (fun n ↦ eLpNorm (fSeq n - f) 1 μ) atTop (𝓝 0) :=
      (tendstoInMeasure_iff_tendsto_Lp_finite le_rfl ENNReal.one_ne_top
        (fun n ↦ memLp_one_iff_integrable.2 (h_memL1 n))
        (memLp_one_iff_integrable.2 hf_integrable)).1
        ⟨h_tendsto_measure, h_uniform.unifIntegrable⟩
    exact ⟨f, (tendstoInMean_iff).2 ⟨h_memL1, hf_integrable, h_tendsto_L1⟩⟩
  tfae_finish

/-- If a real-valued sequence converges in mean to `f` and in measure to `g` with respect to
`μ`, then `f` and `g` agree `μ`-almost everywhere. -/
public theorem TendstoInMean.ae_eq_of_tendstoInMeasure
    {fSeq : ℕ → Ω → ℝ} {f g : Ω → ℝ}
    (h_mean : TendstoInMean μ fSeq f)
    (h_tendsto_measure : TendstoInMeasure μ fSeq atTop g) :
    f =ᵐ[μ] g :=
  tendstoInMeasure_ae_unique h_mean.tendstoInMeasure h_tendsto_measure

end

end MeasureTheory
