/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import ReasLib.Topology.Algebra.Support

/-!
# Real `Lᵖ` seminorms

The real-valued `Lᵖ` seminorm for `p ≥ 1` is bundled on the submodule of
functions satisfying `MemLp`. For an essentially bounded function, an
interpolation estimate controls the higher-exponent seminorm using a
lower-exponent seminorm and the essential bound. If a function belongs to
`Lᵖ` for some positive finite exponent, its extended seminorms converge to
the essential supremum as the exponent tends to infinity. The module also
gives an `L¹` formula for indicators and an error bound for cutting off an
approximant by a function equal to one on the target’s support. Uniform
convergence with eventual support in a set of finite measure gives an
extended `L²` limit.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

/-- Multiplying an approximant `ψ₀` by a real scalar cutoff `η` of absolute value at most
`1` does not increase the extended `L¹(μ)` error relative to `u` if `η` equals `1` on
the topological support of `u`. -/
theorem eLpNorm_sub_smul_le_of_eqOn_tsupport
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u ψ₀ : α → F} {η : α → ℝ}
    (hη_one : Set.EqOn η 1 (tsupport u))
    (hη_norm : ∀ x, |η x| ≤ 1)
    (hError : AEStronglyMeasurable (fun x ↦ u x - η x • ψ₀ x) μ) :
    eLpNorm (fun x ↦ u x - η x • ψ₀ x) 1 μ ≤ eLpNorm (fun x ↦ u x - ψ₀ x) 1 μ := by
  -- After rewriting `u = η • u`, compare pointwise using `‖η x‖ ≤ 1`.
  refine eLpNorm_mono hError fun x ↦ ?_
  have hux : u x = η x • u x := congrFun (Function.eq_smul_of_eqOn_one_tsupport hη_one) x
  calc
    ‖u x - η x • ψ₀ x‖ = ‖η x • u x - η x • ψ₀ x‖ :=
      congrArg (fun z ↦ ‖z - η x • ψ₀ x‖) hux
    _ = ‖η x • (u x - ψ₀ x)‖ := by rw [smul_sub]
    _ ≤ ‖η x‖ * ‖u x - ψ₀ x‖ := norm_smul_le _ _
    _ ≤ ‖u x - ψ₀ x‖ := by
      have hηx : ‖η x‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hη_norm x
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hηx (norm_nonneg (u x - ψ₀ x))

universe u

variable {α : Type u} [MeasurableSpace α]

/-- The real `ℒ^p(μ)` space of functions that are almost everywhere strongly measurable
and have finite `p`-seminorm, viewed as a submodule with pointwise operations. -/
def mem_lp_submodule (p : ENNReal) (μ : Measure α) : Submodule ℝ (α → ℝ) where
  carrier := fun f : α → ℝ ↦ MemLp f p μ
  zero_mem' := MemLp.zero
  add_mem' := fun hf hg ↦ MemLp.add hf hg
  smul_mem' := fun c _ hf ↦ MemLp.const_smul hf c

/-- The underlying function of an element of `mem_lp_submodule p μ` satisfies `MemLp`. -/
lemma memLp_of_mem_lp_submodule {p : ENNReal} {μ : Measure α} (f : mem_lp_submodule p μ) :
    MemLp (f : α → ℝ) p μ :=
  f.2

/-- For `1 ≤ p`, the real-valued `L^p` seminorm on `ℒ^p(μ)` is a seminorm on the
submodule of real-valued functions satisfying `MemLp`. -/
def lpSeminorm (p : ENNReal) (μ : Measure α) (hp : 1 ≤ p) :
    Seminorm ℝ (mem_lp_submodule p μ) :=
  Seminorm.of
    (fun f ↦ lpNorm (f : α → ℝ) p μ)
    (fun f g ↦
      show lpNorm ((f : α → ℝ) + (g : α → ℝ)) p μ ≤
          lpNorm (f : α → ℝ) p μ + lpNorm (g : α → ℝ) p μ from
        lpNorm_add_le (memLp_of_mem_lp_submodule f) hp)
    (fun c f ↦ by
      change lpNorm (c • (f : α → ℝ)) p μ = ‖c‖ * lpNorm (f : α → ℝ) p μ
      simpa only [coe_nnnorm] using lpNorm_const_smul c (f : α → ℝ) μ (p := p))

/-- Evaluating the bundled seminorm gives the usual real-valued `L^p` seminorm
of the underlying function. -/
lemma lpSeminorm_apply {p : ENNReal} {μ : Measure α} (hp : 1 ≤ p)
    (f : mem_lp_submodule p μ) :
    lpSeminorm p μ hp f = lpNorm (f : α → ℝ) p μ :=
  rfl

open Filter Set
open scoped ENNReal Topology

variable {μ : Measure α}

/-- Uniform convergence on a set of finite measure implies convergence in the extended
`L²` seminorm when the differences are eventually supported in that set. -/
theorem tendsto_eLpNorm'_sub_of_tendstoUniformlyOn
    {ι F : Type*} [NormedAddCommGroup F] {l : Filter ι}
    {f : ι → α → F} {g : α → F} {s : Set α} (hμ : μ s < ⊤)
    (hfg : TendstoUniformlyOn f g l s)
    (hs : ∀ᶠ i in l, Function.support (f i - g) ⊆ s) :
    Tendsto (fun i => eLpNorm' (f i - g) 2 μ) l (𝓝 0) := by
  let c : ℝ≥0∞ := μ s ^ ((2 : ℝ≥0∞).toReal⁻¹)
  have hc : c ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) hμ.ne).ne
  have hη : Tendsto (fun η : ℝ => c * ENNReal.ofReal η) (𝓝 0) (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.tendsto (0 : ℝ)
    simpa using ENNReal.Tendsto.const_mul (a := c) h (Or.inr hc)
  refine tendsto_order.2 ⟨fun a ha => (not_lt_zero ha).elim, fun b hb => ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hη.eventually (Iio_mem_nhds hb))
  have hhalf : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  filter_upwards [hs, Metric.tendstoUniformlyOn_iff.mp hfg (δ / 2) (half_pos hδ)]
    with i hi huni
  have hbound : ∀ x, ‖(f i - g) x‖ ≤ δ / 2 := by
    intro x
    by_cases hx : x ∈ s
    · simpa only [Pi.sub_apply, ← dist_eq_norm, dist_comm (f i x)] using (huni x hx).le
    · have hzero : (f i - g) x = 0 :=
        Function.notMem_support.mp (fun h => hx (hi h))
      simpa only [hzero, norm_zero] using (half_pos hδ).le
  have hsupport : (fun x ↦ ‖(f i - g) x‖ₑ ^ (2 : ℝ)).support ⊆ s := by
    intro x hx
    apply hi
    by_contra hx'
    exact hx (by simp [Function.notMem_support.mp hx'])
  have hrestrict : eLpNorm' (f i - g) 2 (μ.restrict s) = eLpNorm' (f i - g) 2 μ := by
    simp only [eLpNorm'_eq_lintegral_enorm, setLIntegral_eq_of_support_subset hsupport]
  rw [← hrestrict]
  have hLp := eLpNorm'_mono_ae (μ := μ.restrict s) (q := 2) (f := f i - g)
    (g := fun _ : α ↦ δ / 2) (by norm_num) (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs, abs_of_pos hδ, abs_of_pos (half_pos hδ)] using hbound x)
  rw [eLpNorm'_const _ (by norm_num), Measure.restrict_apply_univ, ← ofReal_norm,
    Real.norm_eq_abs, abs_of_pos (half_pos hδ)] at hLp
  apply lt_of_le_of_lt _ (hball hhalf)
  simpa [c, one_div, mul_comm] using hLp

/-- For eventually a.e. strongly measurable differences, uniform convergence with support in
a set of finite measure implies convergence in the extended L² norm. -/
theorem tendsto_eLpNorm_sub_of_tendstoUniformlyOn
    {ι F : Type*} [NormedAddCommGroup F] {l : Filter ι}
    {f : ι → α → F} {g : α → F} {s : Set α} (hμ : μ s < ⊤)
    (hfg : TendstoUniformlyOn f g l s)
    (hs : ∀ᶠ i in l, Function.support (f i - g) ⊆ s)
    (h_meas : ∀ᶠ i in l, AEStronglyMeasurable (f i - g) μ) :
    Tendsto (fun i ↦ eLpNorm (f i - g) 2 μ) l (𝓝 0) := by
  refine (tendsto_eLpNorm'_sub_of_tendstoUniformlyOn hμ hfg hs).congr' (h_meas.mono ?_)
  intro i hi
  simpa using (eLpNorm_eq_eLpNorm' (p := 2) (by norm_num) (by simp) hi).symm

/-- At a positive finite exponent, the extended `Lᵖ` seminorm tends to zero along a
countably generated filter if the functions converge to zero almost everywhere, are eventually
almost everywhere strongly measurable, and are eventually dominated almost everywhere
by the norm of a function in `MemLp`. -/
theorem tendsto_eLpNorm_zero_of_dominated
    {ι E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {l : Filter ι} [l.IsCountablyGenerated] {p : ℝ≥0∞} {F : ι → α → E} {g : α → G}
    (hp : 0 < p) (hp_top : p ≠ ∞) (hg : MemLp g p μ)
    (h_meas : ∀ᶠ i in l, AEStronglyMeasurable (F i) μ)
    (h_bound : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x‖ ≤ ‖g x‖)
    (h_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F i x) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (F i) p μ) l (𝓝 0) := by
  have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
  have h_integral :
      Tendsto (fun i ↦ ∫⁻ x, ‖F i x‖ₑ ^ p.toReal ∂μ) l (𝓝 0) := by
    simpa only [lintegral_zero] using
      (tendsto_lintegral_filter_of_dominated_convergence'
        (μ := μ) (F := fun i x ↦ ‖F i x‖ₑ ^ p.toReal) (f := fun _ ↦ 0)
        (fun x ↦ ‖g x‖ₑ ^ p.toReal)
        (h_meas.mono fun i hi ↦
          ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hi.enorm)
        (h_bound.mono fun i hi ↦ hi.mono fun x hx ↦
          ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.mpr hx) hp_real.le)
        (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp.ne' hp_top hg.eLpNorm_lt_top).ne
        (h_lim.mono fun x hx ↦ by
          have hx_norm : Tendsto (fun i ↦ ‖F i x‖ₑ) l (𝓝 0) := by
            simpa only [enorm_zero] using hx.enorm
          simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hp_real] using
            (ENNReal.continuous_rpow_const (y := p.toReal)).continuousAt.tendsto.comp hx_norm))
  have hpow : Tendsto (fun i ↦ (∫⁻ x, ‖F i x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal))
      l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_real)] using
      (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp h_integral
  refine hpow.congr' (h_meas.mono ?_)
  intro i hi
  exact (eLpNorm_eq_lintegral_rpow_enorm_toReal hp.ne' hp_top hi).symm

/-- If a real threshold lies strictly below the extended `L^∞` seminorm, the set on which
the pointwise extended norm exceeds that threshold has positive measure. -/
private lemma measure_ne_zero_of_lt_eLpNorm_top {f : α → ℝ} {c : ℝ}
    (hf : AEStronglyMeasurable f μ)
    (hc : ENNReal.ofReal c < eLpNorm f ∞ μ) :
    μ {x | ENNReal.ofReal c < ‖f x‖ₑ} ≠ 0 := by
  -- If the superlevel set were null, then `‖f x‖ₑ ≤ ENNReal.ofReal c` almost everywhere.
  intro hzero
  have hbound : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ENNReal.ofReal c := by
    have hnull : ∀ᵐ x ∂μ, x ∉ {x | ENNReal.ofReal c < ‖f x‖ₑ} := by
      rw [ae_iff]
      simp [hzero]
    exact hnull.mono fun x hx => by
      simpa [mem_ofPred, not_lt] using hx
  have hle : eLpNorm f ∞ μ ≤ ENNReal.ofReal c := by
    rw [eLpNorm_exponent_top hf]
    exact eLpNormEssSup_le_of_ae_enorm_bound hbound
  exact hc.not_ge hle

/-- For a positive finite extended nonnegative base `a` and `0 ≤ k`, the powers `a ^ (k / q)`
converge to `1` as the nonnegative real exponent parameter `q` tends to infinity. -/
private lemma tendsto_rpow_div_atTop_one {a : ℝ≥0∞} {k : ℝ} (hk : 0 ≤ k) (ha0 : 0 < a)
    (ha_top : a < ∞) :
    Tendsto (fun q : NNReal ↦ a ^ (k / q)) atTop (𝓝 1) := by
  -- Rewrite the base through `a.toReal` and use continuity of the real map `x ↦ a^x` at `0`.
  have hInv : Tendsto (fun q : NNReal ↦ (q : ℝ)⁻¹) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp <| (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have hDiv : Tendsto (fun q : NNReal ↦ k / q) atTop (𝓝 0) := by
    have hMul : Tendsto (fun q : NNReal ↦ k * (q : ℝ)⁻¹) atTop (𝓝 ((k : ℝ) * 0)) :=
      tendsto_const_nhds.mul hInv
    simpa [div_eq_mul_inv] using hMul
  have haReal0 : (0 : ℝ) < a.toReal := ENNReal.toReal_pos ha0.ne' ha_top.ne
  have hReal :
      Tendsto (fun q : NNReal ↦ (a.toReal : ℝ) ^ (k / q)) atTop
        (𝓝 ((a.toReal : ℝ) ^ (0 : ℝ))) := by
    exact (Real.continuousAt_const_rpow haReal0.ne').tendsto.comp hDiv
  have hOfReal :
      Tendsto (fun q : NNReal ↦ ENNReal.ofReal ((a.toReal : ℝ) ^ (k / q))) atTop
        (𝓝 (ENNReal.ofReal ((a.toReal : ℝ) ^ (0 : ℝ)))) := by
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hReal
  have hEq :
      (fun q : NNReal ↦ a ^ (k / q)) =
        fun q : NNReal ↦ ENNReal.ofReal ((a.toReal : ℝ) ^ (k / q)) := by
    funext q
    have hpow :=
      ENNReal.ofReal_rpow_of_nonneg (x := a.toReal) ENNReal.toReal_nonneg
        (div_nonneg hk (show 0 ≤ (q : ℝ) by exact NNReal.coe_nonneg q))
    simpa [ha_top.ne] using hpow
  simpa [hEq, ha_top.ne, Real.rpow_zero] using hOfReal

/-- For a positive finite extended nonnegative base `a`, the powers `a ^ (q : ℝ)⁻¹`
converge to `1` as `q` tends to infinity. -/
private lemma tendsto_rpow_inv_atTop_one {a : ℝ≥0∞} (ha0 : 0 < a) (ha_top : a < ∞) :
    Tendsto (fun q : NNReal ↦ a ^ ((q : ℝ)⁻¹)) atTop (𝓝 1) := by
  simpa [one_div] using
    (tendsto_rpow_div_atTop_one (a := a) (k := 1) (by positivity) ha0 ha_top)

/-- An almost-everywhere bound `‖f x‖₊ ≤ C` controls the extended `L^q` seminorm by
`C ^ (1 - r / q)` times the extended `L^r` seminorm to the power `r / q`, for `0 < r ≤ q`. -/
lemma eLpNorm_le_rpow_mul_of_ae_nnnorm_le {f : α → ℝ} {r q : NNReal} (hr : 0 < r) (hrq : r ≤ q)
    {C : NNReal} (hC : ∀ᵐ x ∂μ, ‖f x‖₊ ≤ C) :
    eLpNorm f (q : ℝ≥0∞) μ ≤
      (C : ℝ≥0∞) ^ (1 - (r : ℝ) / q) * eLpNorm f (r : ℝ≥0∞) μ ^ ((r : ℝ) / q) := by
  have hq : 0 < q := lt_of_lt_of_le hr hrq
  have hq_real : 0 < (q : ℝ) := by exact_mod_cast hq
  have hr_real : 0 < (r : ℝ) := by exact_mod_cast hr
  by_cases hf : AEStronglyMeasurable f μ
  swap
  · have hC_ne : C ≠ 0 := by
      intro hC_zero
      have hzero : f =ᵐ[μ] 0 := hC.mono fun x hx ↦ by
        exact nnnorm_eq_zero.mp (le_antisymm (by simpa [hC_zero] using hx) bot_le)
      exact hf (aestronglyMeasurable_zero.congr hzero.symm)
    have hC_pos : (0 : ℝ≥0∞) < C := by
      exact_mod_cast (pos_iff_ne_zero.mpr hC_ne : 0 < C)
    have hExp : 0 ≤ 1 - (r : ℝ) / q := by
      exact sub_nonneg.mpr ((div_le_iff₀ hq_real).mpr (by simpa using (show (r : ℝ) ≤ q by exact_mod_cast hrq)))
    rw [eLpNorm_of_not_aestronglyMeasurable hf, eLpNorm_of_not_aestronglyMeasurable hf,
      ENNReal.top_rpow_of_pos (div_pos hr_real hq_real),
      ENNReal.mul_top (ne_of_gt (ENNReal.rpow_pos_of_nonneg hC_pos hExp))]
  -- Raise the pointwise bound to compare the `L¹` norms of `|f|^q` and `|f|^r`.
  have hpow :
      ∀ᵐ x ∂μ, ‖f x‖ ^ (q : ℝ) ≤ (C : ℝ) ^ ((q : ℝ) - r) * ‖f x‖ ^ (r : ℝ) := by
    filter_upwards [hC] with x hx
    have hqr : 0 ≤ (q : ℝ) - r := sub_nonneg.mpr (by exact_mod_cast hrq)
    calc
      ‖f x‖ ^ (q : ℝ) = ‖f x‖ ^ (((q : ℝ) - r) + r) := by
        congr 2
        ring
      _ = ‖f x‖ ^ ((q : ℝ) - r) * ‖f x‖ ^ (r : ℝ) := by
        simpa using (Real.rpow_add_of_nonneg (norm_nonneg _) hqr hr.le :
          ‖f x‖ ^ (((q : ℝ) - r) + r) = ‖f x‖ ^ ((q : ℝ) - r) * ‖f x‖ ^ (r : ℝ))
      _ ≤ (C : ℝ) ^ ((q : ℝ) - r) * ‖f x‖ ^ (r : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
        exact Real.rpow_le_rpow (norm_nonneg _) (by exact_mod_cast hx) hqr
  have hpow' :
      ∀ᵐ x ∂μ,
        ‖‖f x‖ ^ (q : ℝ)‖ ≤ (C : ℝ) ^ ((q : ℝ) - r) * ‖‖f x‖ ^ (r : ℝ)‖ := by
    filter_upwards [hpow] with x hx
    have hq_nonneg : 0 ≤ ‖f x‖ ^ (q : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have hr_nonneg : 0 ≤ ‖f x‖ ^ (r : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have hr_eq : ‖‖f x‖ ^ (r : ℝ)‖ = ‖f x‖ ^ (r : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
    rw [Real.norm_eq_abs, abs_of_nonneg hq_nonneg, hr_eq]
    exact hx
  have hL1 :
      eLpNorm (fun x ↦ ‖f x‖ ^ (q : ℝ)) 1 μ ≤
        ENNReal.ofReal ((C : ℝ) ^ ((q : ℝ) - r)) *
          eLpNorm (fun x ↦ ‖f x‖ ^ (r : ℝ)) 1 μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((Real.continuous_rpow_const hq_real.le).comp_aestronglyMeasurable hf.norm) hpow' 1
  have hqpow :
      eLpNorm (fun x ↦ ‖f x‖ ^ (q : ℝ)) 1 μ = eLpNorm f q μ ^ (q : ℝ) := by
    simpa using (eLpNorm_norm_rpow (p := (1 : ℝ≥0∞)) (μ := μ) f hf hq_real)
  have hrpow :
      eLpNorm (fun x ↦ ‖f x‖ ^ (r : ℝ)) 1 μ = eLpNorm f r μ ^ (r : ℝ) := by
    simpa using (eLpNorm_norm_rpow (p := (1 : ℝ≥0∞)) (μ := μ) f hf hr_real)
  rw [hqpow, hrpow] at hL1
  have hroot := ENNReal.rpow_le_rpow hL1 (inv_nonneg.2 hq_real.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq_real.le)] at hroot
  have hqmul : (q : ℝ) * (q : ℝ)⁻¹ = 1 := by field_simp [hq_real.ne]
  rw [← ENNReal.rpow_mul, hqmul, ENNReal.rpow_one] at hroot
  have hq_nonneg : 0 ≤ 1 - (r : ℝ) / q := by
    have hqr : 0 ≤ (q : ℝ) - r := sub_nonneg.mpr (by exact_mod_cast hrq)
    have hexp : ((q : ℝ) - r) * (q : ℝ)⁻¹ = 1 - (r : ℝ) / q := by
      field_simp [hq_real.ne]
    rw [← hexp]
    exact mul_nonneg hqr (inv_nonneg.2 hq_real.le)
  have hCsplit :
      ENNReal.ofReal ((C : ℝ) ^ ((q : ℝ) - r)) ^ ((q : ℝ)⁻¹) =
        (C : ℝ≥0∞) ^ (1 - (r : ℝ) / q) := by
    have hexp : ((q : ℝ) - r) * (q : ℝ)⁻¹ = 1 - (r : ℝ) / q := by
      field_simp [hq_real.ne]
    calc
      ENNReal.ofReal ((C : ℝ) ^ ((q : ℝ) - r)) ^ ((q : ℝ)⁻¹)
          = ENNReal.ofReal (((C : ℝ) ^ ((q : ℝ) - r)) ^ ((q : ℝ)⁻¹)) := by
              exact
                (ENNReal.ofReal_rpow_of_nonneg
                  (x := (C : ℝ) ^ ((q : ℝ) - r))
                  (Real.rpow_nonneg C.2 _)
                  (inv_nonneg.2 hq_real.le))
      _ = ENNReal.ofReal ((C : ℝ) ^ (((q : ℝ) - r) * (q : ℝ)⁻¹)) := by
        congr 1
        exact (Real.rpow_mul C.2 _ _).symm
      _ = (C : ℝ≥0∞) ^ (1 - (r : ℝ) / q) := by
        rw [hexp]
        simpa using
          (ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ (C : ℝ) by exact C.2) hq_nonneg).symm
  have hrsplit :
      (eLpNorm f r μ ^ (r : ℝ)) ^ ((q : ℝ)⁻¹) = eLpNorm f r μ ^ ((r : ℝ) / q) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (ENNReal.rpow_mul (eLpNorm f r μ) (r : ℝ) ((q : ℝ)⁻¹)).symm
  rw [hCsplit, hrsplit] at hroot
  exact hroot

/-- If a real-valued function belongs to `L^p(μ)` at some positive finite exponent, then
its extended finite-exponent seminorms converge to its extended `L^∞` seminorm as `p → ∞`. -/
-- Proof sketch: compare the seminorms for different exponents using the standard `eLpNorm`
-- comparison inequalities, use the finite-exponent hypothesis to control all large exponents, and
-- identify the limiting upper and lower bounds with `eLpNorm f ∞ μ`.
theorem tendsto_eLpNorm_atTop_of_exists_memLp {f : α → ℝ}
    (hfin : ∃ p : NNReal, 0 < p ∧ MemLp f p μ) :
    Tendsto (fun p : NNReal ↦ eLpNorm f p μ) atTop (𝓝 (eLpNorm f ∞ μ)) := by
  -- Use positive-measure superlevel sets for the lower bound and an a.e. bound for the upper bound.
  rcases hfin with ⟨r, hr, hf⟩
  by_cases hL0 : eLpNorm f ∞ μ = 0
  · -- If the `L^∞` seminorm is zero, then `f = 0` almost everywhere and every `eLpNorm` vanishes.
    have hzero : f =ᵐ[μ] 0 := by
      rwa [eLpNorm_exponent_top hf.aestronglyMeasurable, eLpNormEssSup_eq_zero_iff] at hL0
    have hfun :
        (fun p : NNReal ↦ eLpNorm f p μ) =ᶠ[atTop] fun _ ↦ (0 : ℝ≥0∞) := by
      refine Eventually.of_forall ?_
      intro p
      exact eLpNorm_eq_zero_of_ae_zero hzero
    simpa [hL0] using (tendsto_congr' hfun).2 (tendsto_const_nhds : Tendsto (fun _ : NNReal ↦ (0 : ℝ≥0∞)) atTop (𝓝 0))
  have hLower :
      ∀ ⦃a : ℝ≥0∞⦄, a < eLpNorm f ∞ μ → ∀ᶠ q : NNReal in atTop, a < eLpNorm f q μ := by
    intro a ha
    obtain ⟨c, hac, hcL⟩ := exists_between ha
    have hc_top : c < ∞ := lt_of_lt_of_le hcL le_top
    have hc_pos : 0 < c := zero_le.trans_lt hac
    let g : α → ℝ := hf.aestronglyMeasurable.mk f
    let s : Set α := {x | c < ‖g x‖ₑ}
    have hg_eq : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
    have hg_mem : MemLp g r μ := hf.ae_eq hg_eq
    have hs : MeasurableSet s := by
      simpa [s, g] using measurableSet_lt measurable_const hf.aestronglyMeasurable.measurable_mk.enorm
    have hμs_ne_zero : μ s ≠ 0 := by
      have hcL' : ENNReal.ofReal c.toReal < eLpNorm g ∞ μ := by
        simpa [g, ENNReal.ofReal_toReal hc_top.ne, eLpNorm_congr_ae hg_eq] using hcL
      simpa [s, g, ENNReal.ofReal_toReal hc_top.ne] using
        measure_ne_zero_of_lt_eLpNorm_top (f := g) (c := c.toReal) hg_mem.aestronglyMeasurable hcL'
    let t : Set α := {x | c.toNNReal ≤ ‖g x‖₊}
    have hcNN0 : c.toNNReal ≠ 0 := by
      intro hc0
      have : c = 0 := by simpa [hc0] using (ENNReal.coe_toNNReal hc_top.ne).symm
      exact hc_pos.ne' this
    have hμt_top : μ t < ∞ := by
      simpa [t, g] using
        hg_mem.meas_ge_lt_top (μ := μ) (by exact_mod_cast hr.ne') (by simp) hcNN0
    have hst : s ⊆ t := by
      intro x hx
      simp only [s, t, mem_ofPred] at hx ⊢
      exact ENNReal.coe_le_coe.mp (by
        simpa only [ENNReal.coe_toNNReal hc_top.ne, enorm_eq_nnnorm] using hx.le)
    have hμs_top : μ s < ∞ := lt_of_le_of_lt (measure_mono hst) hμt_top
    have hsBound : ∀ᵐ x ∂μ, x ∈ s → c.toNNReal ≤ ‖g x‖₊ := by
      refine Eventually.of_forall ?_
      intro x hx
      simp only [s, mem_ofPred] at hx
      exact ENNReal.coe_le_coe.mp (by
        simpa only [ENNReal.coe_toNNReal hc_top.ne, enorm_eq_nnnorm] using hx.le)
    have hPow : Tendsto (fun q : NNReal ↦ μ s ^ ((q : ℝ)⁻¹)) atTop (𝓝 1) :=
      tendsto_rpow_inv_atTop_one
        (pos_iff_ne_zero.mpr hμs_ne_zero)
        hμs_top
    have hProd : Tendsto (fun q : NNReal ↦ c * μ s ^ ((q : ℝ)⁻¹)) atTop (𝓝 c) := by
      simpa using ENNReal.Tendsto.const_mul hPow (Or.inr hc_top.ne)
    have hGt : ∀ᶠ q : NNReal in atTop, a < c * μ s ^ ((q : ℝ)⁻¹) :=
      hProd.eventually (Ioi_mem_nhds hac)
    have hLe : ∀ᶠ q : NNReal in atTop, c * μ s ^ ((q : ℝ)⁻¹) ≤ eLpNorm f q μ := by
      filter_upwards [eventually_gt_atTop (0 : NNReal)] with q hq
      have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq.ne'
      have hqLe : c.toNNReal • μ s ^ (1 / (q : ℝ)) ≤ eLpNorm g q μ :=
        le_eLpNorm_of_bddBelow (μ := μ) (p := (q : ℝ≥0∞)) hq0 (by simp)
          (C := c.toNNReal) (s := s) hsBound
      have hEq : eLpNorm g q μ = eLpNorm f q μ := by
        simpa using (eLpNorm_congr_ae hg_eq.symm : eLpNorm g q μ = eLpNorm f q μ)
      have hRewrite :
          c * μ s ^ ((q : ℝ)⁻¹) ≤ eLpNorm f q μ := by
        simpa [one_div, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal hc_top.ne] using
          hqLe.trans_eq hEq
      exact hRewrite
    exact (hGt.and hLe).mono fun q hq ↦ lt_of_lt_of_le hq.1 hq.2
  by_cases hLtop : eLpNorm f ∞ μ = ∞
  · refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      exact hLower ha
    · intro b hb
      simp [hLtop] at hb
  · have hUpper :
        ∀ ⦃b : ℝ≥0∞⦄, eLpNorm f ∞ μ < b → ∀ᶠ q : NNReal in atTop, eLpNorm f q μ < b := by
      intro b hb
      obtain ⟨B, hLB, hBb⟩ := exists_between hb
      have hB_top : B < ∞ := lt_of_lt_of_le hBb le_top
      have hB_pos : 0 < B := zero_le.trans_lt hLB
      have hBound : ∀ᵐ x ∂μ, ‖f x‖₊ ≤ B.toNNReal := by
        filter_upwards [enorm_ae_le_eLpNormEssSup f μ] with x hx
        have hx' : ‖f x‖ₑ ≤ B := by
          exact hx.trans (by simpa only [eLpNorm_exponent_top hf.aestronglyMeasurable] using hLB.le)
        exact ENNReal.coe_le_coe.mp <| by
          simpa only [ENNReal.coe_toNNReal hB_top.ne, enorm_eq_nnnorm] using hx'
      have hA_pos : 0 < eLpNorm f r μ := by
        by_contra hA
        have hA0 : eLpNorm f r μ = 0 := by
          exact le_antisymm (le_of_not_gt hA) zero_le
        have hzero : f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff (by exact_mod_cast hr.ne')).mp hA0
        have : eLpNorm f ∞ μ = 0 := by
          rw [eLpNorm_congr_ae hzero, eLpNorm_zero]
        exact hL0 this
      have hA_top : eLpNorm f r μ < ∞ := hf.eLpNorm_lt_top
      have hUpperControl :
          Tendsto
            (fun q : NNReal ↦
              ENNReal.ofReal
                ((B.toReal : ℝ) ^ (1 - (r : ℝ) / q) *
                  (eLpNorm f r μ).toReal ^ ((r : ℝ) / q)))
            atTop (𝓝 B) := by
        have hDiv :
            Tendsto (fun q : NNReal ↦ (r : ℝ) / q) atTop (𝓝 0) := by
          have hInv : Tendsto (fun q : NNReal ↦ (q : ℝ)⁻¹) atTop (𝓝 0) := by
            exact tendsto_inv_atTop_zero.comp <| (NNReal.tendsto_coe_atTop.2 tendsto_id)
          have hMul :
              Tendsto (fun q : NNReal ↦ (r : ℝ) * (q : ℝ)⁻¹) atTop
                (𝓝 (((r : ℝ)) * 0)) := tendsto_const_nhds.mul hInv
          simpa [div_eq_mul_inv] using hMul
        have hOneSub :
            Tendsto (fun q : NNReal ↦ (1 : ℝ) - (r : ℝ) / q) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds.sub hDiv)
        have hBreal0 : (B.toReal : ℝ) ≠ 0 :=
          (ENNReal.toReal_pos hB_pos.ne' hB_top.ne).ne'
        have hAreal0 : ((eLpNorm f r μ).toReal : ℝ) ≠ 0 :=
          (ENNReal.toReal_pos hA_pos.ne' hA_top.ne).ne'
        have hBpow :
            Tendsto (fun q : NNReal ↦ (B.toReal : ℝ) ^ (1 - (r : ℝ) / q)) atTop
              (𝓝 ((B.toReal : ℝ) ^ (1 : ℝ))) := by
          exact (Real.continuousAt_const_rpow hBreal0).tendsto.comp hOneSub
        have hApow :
            Tendsto (fun q : NNReal ↦ (eLpNorm f r μ).toReal ^ ((r : ℝ) / q)) atTop
              (𝓝 ((eLpNorm f r μ).toReal ^ (0 : ℝ))) := by
          exact (Real.continuousAt_const_rpow hAreal0).tendsto.comp hDiv
        have hMul := hBpow.mul hApow
        have hOfReal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hMul
        simpa [Function.comp_def, ENNReal.ofReal_toReal hB_top.ne, Real.rpow_one, Real.rpow_zero]
          using hOfReal
      have hEventuallyControl :
          ∀ᶠ q : NNReal in atTop,
            ENNReal.ofReal
                ((B.toReal : ℝ) ^ (1 - (r : ℝ) / q) *
                  (eLpNorm f r μ).toReal ^ ((r : ℝ) / q)) < b :=
        hUpperControl.eventually (Iio_mem_nhds hBb)
      have hEventuallyBound :
          ∀ᶠ q : NNReal in atTop, eLpNorm f q μ ≤
            ENNReal.ofReal
                ((B.toReal : ℝ) ^ (1 - (r : ℝ) / q) *
                  (eLpNorm f r μ).toReal ^ ((r : ℝ) / q)) := by
        filter_upwards [eventually_ge_atTop r] with q hq
        have hInterp := eLpNorm_le_rpow_mul_of_ae_nnnorm_le hr hq hBound
        have hq_nonneg : 0 ≤ 1 - (r : ℝ) / q := by
          have hq_pos : (0 : ℝ) < q := by exact_mod_cast lt_of_lt_of_le hr hq
          have hqr' : (r : ℝ) ≤ q := by exact_mod_cast hq
          have hqr : (r : ℝ) / q ≤ 1 := by
            calc
              (r : ℝ) / q ≤ q / q := div_le_div_of_nonneg_right hqr' hq_pos.le
              _ = 1 := by field_simp [hq_pos.ne]
          exact sub_nonneg.mpr hqr
        have hr_nonneg : 0 ≤ (r : ℝ) / q := by
          exact div_nonneg hr.le (show 0 ≤ (q : ℝ) by exact NNReal.coe_nonneg q)
        have hInterp' :
            eLpNorm f q μ ≤ B ^ (1 - (r : ℝ) / q) * eLpNorm f r μ ^ ((r : ℝ) / q) := by
          simpa [ENNReal.coe_toNNReal hB_top.ne] using hInterp
        have hEq :
            (B : ℝ≥0∞) ^ (1 - (r : ℝ) / q) * eLpNorm f r μ ^ ((r : ℝ) / q) =
              ENNReal.ofReal
                ((B.toReal : ℝ) ^ (1 - (r : ℝ) / q) *
                  (eLpNorm f r μ).toReal ^ ((r : ℝ) / q)) := by
          rw [← ENNReal.ofReal_toReal hB_top.ne, ← ENNReal.ofReal_toReal hA_top.ne]
          rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq_nonneg]
          rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr_nonneg]
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
          simp [ENNReal.ofReal_toReal hB_top.ne, ENNReal.ofReal_toReal hA_top.ne]
        exact hInterp'.trans_eq hEq
      exact (hEventuallyBound.and hEventuallyControl).mono fun q hq ↦ lt_of_le_of_lt hq.1 hq.2
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      exact hLower ha
    · intro b hb
      exact hUpper hb

/-- At exponent one, the extended seminorm of a real function indicated on a measurable
set is the restricted lower integral of its absolute value. -/
lemma eLpNorm_indicator_one_eq_setLIntegral_abs (f : α → ℝ) {s : Set α} (hs : MeasurableSet s)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (s.indicator f) 1 μ = ∫⁻ x in s, ENNReal.ofReal |f x| ∂μ := by
  -- Convert the `L¹` seminorm into the restricted `lintegral` of `|f|`.
  rw [MeasureTheory.eLpNorm_one_eq_lintegral_enorm (hf.indicator hs)]
  simp_rw [enorm_indicator_eq_indicator_enorm]
  rw [MeasureTheory.lintegral_indicator hs]
  refine lintegral_congr_ae ?_
  filter_upwards with x
  simp [Real.enorm_eq_ofReal_abs]

end MeasureTheory
