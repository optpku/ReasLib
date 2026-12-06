/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/

module

public import Mathlib.Data.List.TFAE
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

/-- By Hölder’s inequality, if almost everywhere strongly measurable real functions
converge in the extended L² seminorm to an L² limit, their squares converge in the L¹ seminorm. -/
public theorem tendsto_eLpNorm_sq_sub_of_tendsto_L2
    (f : Ω → ℝ) (g : ℕ → Ω → ℝ) (μ : Measure Ω)
    (hg_meas : ∀ k, AEStronglyMeasurable (g k) μ) (hf_mem : MemLp f 2 μ)
    (h_tend : Tendsto (fun k => eLpNorm (f - g k) 2 μ) atTop (nhds 0)) :
    Tendsto (fun k => eLpNorm (fun x => (g k x)^2 - (f x)^2) (1 : ENNReal) μ) atTop (nhds 0) := by
  have h_holder : ∀ k,
      eLpNorm (fun x => (g k x)^2 - (f x)^2) (1 : ENNReal) μ ≤
        eLpNorm (fun x => g k x - f x) 2 μ * eLpNorm (fun x => g k x + f x) 2 μ := by
    intro k
    have h_meas1 : AEStronglyMeasurable (fun x => g k x - f x) μ :=
      (hg_meas k).sub hf_mem.aestronglyMeasurable
    have h_meas2 : AEStronglyMeasurable (fun x => g k x + f x) μ :=
      (hg_meas k).add hf_mem.aestronglyMeasurable
    have h_bound :
        ∀ᵐ x ∂μ,
          ‖(g k x - f x) * (g k x + f x)‖ ≤
            (1 : ℝ) * ‖g k x - f x‖ * ‖g k x + f x‖ := by
      refine Eventually.of_forall ?_
      intro x
      simp [norm_mul]
    have h_holder' := (eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 2) (q := 2) (r := 1)
        h_meas1 h_meas2 (fun a b => a * b) 1 h_bound)
    have h_eq : (fun x => (g k x)^2 - (f x)^2) =
        fun x => (g k x - f x) * (g k x + f x) := by
      ext x
      ring
    simpa [h_eq, mul_comm, mul_left_comm, mul_assoc] using h_holder'
  have h_tend' : Tendsto (fun k => eLpNorm (fun x => g k x - f x) 2 μ) atTop (nhds 0) := by
    refine h_tend.congr' ?_
    filter_upwards with k
    calc
      eLpNorm (f - g k) 2 μ
          = eLpNorm (fun x => f x - g k x) 2 μ := by
              rfl
      _ = eLpNorm (fun x => -(f x - g k x)) 2 μ := by
              symm
              exact eLpNorm_neg (fun x => f x - g k x) (2 : ENNReal) μ
      _ = eLpNorm (fun x => g k x - f x) 2 μ := by
              simp
  have h_eventually_small : ∀ᶠ k in atTop, eLpNorm (fun x => g k x - f x) 2 μ ≤ 1 := by
    have := (ENNReal.tendsto_nhds_zero.mp h_tend') 1 (by simp)
    filter_upwards [this] with k hk
    exact hk
  have h_bound_add : ∀ᶠ k in atTop,
      eLpNorm (fun x => g k x + f x) 2 μ ≤
        1 + 2 * eLpNorm f 2 μ := by
    filter_upwards [h_eventually_small] with k hk
    have h_meas1 : AEStronglyMeasurable (fun x => g k x - f x) μ :=
      (hg_meas k).sub hf_mem.aestronglyMeasurable
    have h_meas2 : AEStronglyMeasurable (fun x => (2 : ℝ) * f x) μ :=
      hf_mem.aestronglyMeasurable.const_mul (2 : ℝ)
    have h_tri := eLpNorm_add_le h_meas1 h_meas2 (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h_eq : (fun x => g k x + f x) = fun x => (g k x - f x) + (2 : ℝ) * f x := by
      funext x
      ring
    have h_scale : eLpNorm (fun x => (2 : ℝ) * f x) 2 μ = 2 * eLpNorm f 2 μ := by
      have h_scale' :
          eLpNorm ((2 : ℝ) • f) 2 μ = ‖(2 : ℝ)‖ₑ * eLpNorm f 2 μ := by
        simpa using
          (eLpNorm_const_smul (c := (2 : ℝ)) (f := f) (p := (2 : ℝ≥0∞)) (μ := μ))
      have h_norm : (‖(2 : ℝ)‖ₑ : ℝ≥0∞) = 2 := by
        rw [Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have h_eq : (fun x => (2 : ℝ) * f x) = (2 : ℝ) • f := by
        funext x
        simp
      simpa [h_eq, h_norm] using h_scale'
    have h_tri' : eLpNorm (fun x => g k x + f x) 2 μ ≤
        eLpNorm (fun x => g k x - f x) 2 μ + 2 * eLpNorm f 2 μ := by
      have h_tri'' :
          eLpNorm (fun x => (g k x - f x) + (2 : ℝ) * f x) 2 μ ≤
            eLpNorm (fun x => g k x - f x) 2 μ + eLpNorm (fun x => (2 : ℝ) * f x) 2 μ := by
        have h_add :
            ((fun x => g k x - f x) + fun x => (2 : ℝ) * f x) =
              fun x => (g k x - f x) + (2 : ℝ) * f x := by
          funext x
          rfl
        simpa [h_add] using h_tri
      simpa [h_eq, h_scale] using h_tri''
    have h_bound :
        eLpNorm (fun x => g k x - f x) 2 μ + 2 * eLpNorm f 2 μ ≤
          1 + 2 * eLpNorm f 2 μ := by
      simpa [add_comm, add_left_comm, add_assoc] using
        (add_le_add_right hk (2 * eLpNorm f 2 μ))
    exact le_trans h_tri' h_bound
  have h_mul_tend :
      Tendsto (fun k => (1 + 2 * eLpNorm f 2 μ) * eLpNorm (fun x => g k x - f x) 2 μ)
        atTop (nhds 0) := by
    have hf_ne : eLpNorm f 2 μ ≠ ∞ := by
      exact ne_of_lt hf_mem.eLpNorm_lt_top
    have h_const_ne : (1 + 2 * eLpNorm f 2 μ) ≠ ∞ := by
      apply ENNReal.add_ne_top.2
      constructor
      · simp
      · exact ENNReal.mul_ne_top (by simp) hf_ne
    have h_tend_mul :=
      ENNReal.Tendsto.const_mul h_tend' (Or.inr h_const_ne)
    simpa [mul_zero] using h_tend_mul
  refine
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds) h_mul_tend ?_ ?_)
  · filter_upwards with k
    exact (by simp)
  · filter_upwards [h_bound_add] with k hk
    have h_le := h_holder k
    have h_mul :
        eLpNorm (fun x => g k x - f x) 2 μ * eLpNorm (fun x => g k x + f x) 2 μ ≤
          eLpNorm (fun x => g k x - f x) 2 μ * (1 + 2 * eLpNorm f 2 μ) := by
      have h_mul' :=
        mul_le_mul_right hk (eLpNorm (fun x => g k x - f x) 2 μ)
      simpa [mul_comm] using h_mul'
    have h_mul' :
        eLpNorm (fun x => g k x - f x) 2 μ * eLpNorm (fun x => g k x + f x) 2 μ ≤
          (1 + 2 * eLpNorm f 2 μ) * eLpNorm (fun x => g k x - f x) 2 μ := by
      simpa [mul_comm] using h_mul
    exact le_trans h_le h_mul'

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

/-- For `1 ≤ p`, convergence in `L^p(μ)` implies convergence in measure to the same limit. -/
theorem TendstoInLp.tendstoInMeasure (h : TendstoInLp p μ fSeq f) :
    TendstoInMeasure μ fSeq atTop f := by
  have hp_ne_zero : p ≠ 0 := (lt_of_lt_of_le zero_lt_one ‹Fact (1 ≤ p)›.out).ne'
  exact tendstoInMeasure_of_tendsto_eLpNorm hp_ne_zero
    (fun n ↦ (h.memLpSeq n).aestronglyMeasurable) h.memLp.aestronglyMeasurable h.tendsto_eLpNorm

end

variable {Ω : Type u} [MeasurableSpace Ω]

/-- For a nonzero exponent `p`, if each `f n` and `g` are almost everywhere strongly
measurable and the extended `Lᵖ(μ)` seminorm of `f n - g` tends to zero, there is a
strictly increasing subsequence along which `f n` converges pointwise to `g`
`μ`-almost everywhere. -/
public theorem exists_seq_tendsto_ae_of_tendsto_eLpNorm
    {E : Type v} [NormedAddCommGroup E] {μ : Measure Ω} {p : ℝ≥0∞}
    {f : ℕ → Ω → E} {g : Ω → E} (hp : p ≠ 0)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ)
    (hfg : Tendsto (fun n ↦ eLpNorm (f n - g) p μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂μ, Tendsto (fun i ↦ f (ns i) x) atTop (𝓝 (g x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm hp hf hg hfg).exists_seq_tendsto_ae

/-- For `1 ≤ p`, a sequence of real-valued `L^p(μ)` functions has a limit in `L^p(μ)` if and
only if its associated sequence in the canonical space `Lp ℝ p μ` is Cauchy. Completeness of
`Lp ℝ p μ` gives a limit class, represented by a function via the canonical coercion. -/
public theorem exists_tendstoInLp_iff_cauchySeq {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (fSeq : ℕ → Ω → ℝ) (h_memLp : ∀ n, MemLp (fSeq n) p μ) :
    (∃ f : Ω → ℝ, TendstoInLp p μ fSeq f) ↔
      CauchySeq (fun n ↦ (h_memLp n).toLp (fSeq n)) := by
  constructor
  · rintro ⟨f, h_tendsto⟩
    have h_toLp :
        (fun n ↦ (h_tendsto.memLpSeq n).toLp (fSeq n)) =
          fun n ↦ (h_memLp n).toLp (fSeq n) := by
      funext n
      exact MemLp.toLp_congr (h_tendsto.memLpSeq n) (h_memLp n) EventuallyEq.rfl
    simpa only [h_toLp] using h_tendsto.tendsto_toLp.cauchySeq
  · intro h_cauchy
    obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete h_cauchy
    refine ⟨(F : Ω → ℝ), h_memLp, Lp.memLp F, ?_⟩
    simpa only [Lp.toLp_coeFn] using hF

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

/-- For `1 ≤ p`, if a real-valued sequence converges in `L^p(μ)` to `f` and in measure to `g`,
then the two limits agree `μ`-almost everywhere by uniqueness of limits in measure. -/
public theorem TendstoInLp.ae_eq_of_tendstoInMeasure {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {fSeq : ℕ → Ω → ℝ} {f g : Ω → ℝ}
    (h_tendsto_lp : TendstoInLp p μ fSeq f) (h_tendsto_measure : TendstoInMeasure μ fSeq atTop g) :
    f =ᵐ[μ] g :=
  tendstoInMeasure_ae_unique h_tendsto_lp.tendstoInMeasure h_tendsto_measure

/-- For `1 ≤ p`, two `L^p(μ)` limits of the same real-valued sequence agree
`μ`-almost everywhere. -/
public theorem TendstoInLp.ae_eq {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {fSeq : ℕ → Ω → ℝ} {f g : Ω → ℝ}
    (h_tendsto_f : TendstoInLp p μ fSeq f) (h_tendsto_g : TendstoInLp p μ fSeq g) :
    f =ᵐ[μ] g :=
  h_tendsto_f.ae_eq_of_tendstoInMeasure h_tendsto_g.tendstoInMeasure

variable {E : Type v} [NormedAddCommGroup E]
variable (μ : Measure Ω) (fSeq : ℕ → Ω → E) (f : Ω → E)

/-- A sequence `fₙ : Ω → E` converges in mean to `f` with respect to `μ`
exactly when the corresponding elements of the canonical `L¹(μ)` space converge to the class of
`f`; equivalently, every term and the limit are integrable and the `L¹`-seminorm errors
`eLpNorm (fₙ - f) 1 μ` tend to `0`. -/
public abbrev TendstoInMean : Prop :=
  ∃ h_memLpSeq : ∀ n, MemLp (fSeq n) 1 μ,
    ∃ h_memLp : MemLp f 1 μ,
      Tendsto (fun n ↦ (h_memLpSeq n).toLp (fSeq n)) atTop (𝓝 (h_memLp.toLp f))

/-- Every term of a sequence that converges in mean belongs to `L¹(μ)`. -/
public theorem TendstoInMean.memLpSeq {μ : Measure Ω} {fSeq : ℕ → Ω → E} {f : Ω → E}
    (h : TendstoInMean μ fSeq f) :
    ∀ n, MemLp (fSeq n) 1 μ := by
  rcases h with ⟨h_memLpSeq, -, -⟩
  exact h_memLpSeq

/-- The limit of a sequence that converges in mean belongs to `L¹(μ)`. -/
public theorem TendstoInMean.memLp {μ : Measure Ω} {fSeq : ℕ → Ω → E} {f : Ω → E}
    (h : TendstoInMean μ fSeq f) :
    MemLp f 1 μ := by
  rcases h with ⟨-, h_memLp, -⟩
  exact h_memLp

/-- If a sequence converges in mean to `f`, its canonical `L¹(μ)` classes converge to
the class of `f` in `MeasureTheory.Lp`. -/
public theorem TendstoInMean.tendsto_toLp {μ : Measure Ω} {fSeq : ℕ → Ω → E} {f : Ω → E}
    (h : TendstoInMean μ fSeq f) :
    Tendsto (fun n ↦ (h.memLpSeq n).toLp (fSeq n)) atTop (𝓝 (h.memLp.toLp f)) := by
  rcases h with ⟨h_memLpSeq, h_memLp, h_tendsto⟩
  simpa using h_tendsto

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
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fSeq h.memLpSeq f h.memLp).1 h.tendsto_toLp

/-- A sequence converges in mean to `f` if and only if each term and `f` are
integrable with respect to `μ` and the `L¹`-seminorm errors tend to zero. -/
public theorem tendstoInMean_iff {μ : Measure Ω} {fSeq : ℕ → Ω → E} {f : Ω → E} :
    TendstoInMean μ fSeq f ↔
      (∀ n, Integrable (fSeq n) μ) ∧
        Integrable f μ ∧
        Tendsto (fun n ↦ eLpNorm (fSeq n - f) 1 μ) atTop (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ⟨h.integrableSeq, h.integrable, h.tendsto_eLpNorm⟩
  · rcases h with ⟨h_intSeq, h_int, h_tendsto⟩
    let h_memLpSeq : ∀ n, MemLp (fSeq n) 1 μ := fun n ↦ memLp_one_iff_integrable.mpr (h_intSeq n)
    let h_memLp : MemLp f 1 μ := memLp_one_iff_integrable.mpr h_int
    refine ⟨h_memLpSeq, h_memLp, ?_⟩
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fSeq h_memLpSeq f h_memLp).2 h_tendsto

/-- If a sequence converges in mean with respect to `μ` to both `f` and `g`, then `f` and `g`
are equal `μ`-almost everywhere. The two sequences of canonical `L¹(μ)` classes coincide, so
uniqueness of limits in `L¹(μ)` gives equality of the limit classes. -/
public theorem TendstoInMean.ae_eq {μ : Measure Ω} {fSeq : ℕ → Ω → E} {f g : Ω → E}
    (h_f : TendstoInMean μ fSeq f) (h_g : TendstoInMean μ fSeq g) : f =ᵐ[μ] g := by
  have h_seq :
      (fun n ↦ (h_f.memLpSeq n).toLp (fSeq n)) =
        fun n ↦ (h_g.memLpSeq n).toLp (fSeq n) := by
    funext n
    exact MemLp.toLp_congr (h_f.memLpSeq n) (h_g.memLpSeq n) EventuallyEq.rfl
  have h_eq : h_f.memLp.toLp f = h_g.memLp.toLp g :=
    tendsto_nhds_unique h_f.tendsto_toLp (h_seq.symm ▸ h_g.tendsto_toLp)
  exact (MemLp.toLp_eq_toLp_iff h_f.memLp h_g.memLp).mp h_eq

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
  tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (fun n ↦ (h.memLpSeq n).aestronglyMeasurable) h.memLp.aestronglyMeasurable h.tendsto_eLpNorm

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
  let fLp : ℕ → Lp ℝ 1 μ := fun n ↦ (memLp_one_iff_integrable.2 (h_memL1 n)).toLp (fSeq n)
  have h_pairwise_eq :
      (fun n : ℕ × ℕ ↦ eLpNorm (⇑(fLp n.1) - ⇑(fLp n.2)) 1 μ) =
        fun n : ℕ × ℕ ↦ eLpNorm (fSeq n.1 - fSeq n.2) 1 μ := by
    funext n
    apply eLpNorm_congr_ae
    filter_upwards
      [(memLp_one_iff_integrable.2 (h_memL1 n.1)).coeFn_toLp,
        (memLp_one_iff_integrable.2 (h_memL1 n.2)).coeFn_toLp] with x hx₁ hx₂
    simp [fLp, hx₁, hx₂]
  have hLp_cauchy : CauchySeq fLp := by
    exact (Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm fLp).2 <| by
      simpa only [h_pairwise_eq] using h_cauchy
  obtain ⟨fLpLim, hLp_tendsto⟩ := cauchySeq_tendsto_of_complete hLp_cauchy
  let f : Ω → ℝ := fLpLim
  have hf_memLp : MemLp f 1 μ := Lp.memLp fLpLim
  have hf_integrable : Integrable f μ := memLp_one_iff_integrable.1 hf_memLp
  have h_tendsto_toLp :
      Tendsto (fun n ↦ (memLp_one_iff_integrable.2 (h_memL1 n)).toLp (fSeq n)) atTop
        (𝓝 (hf_memLp.toLp f)) := by
    simpa only [f, Lp.toLp_coeFn] using hLp_tendsto
  have h_tendsto_norm :
      Tendsto (fun n ↦ eLpNorm (fSeq n - f) 1 μ) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fSeq
      (fun n ↦ memLp_one_iff_integrable.2 (h_memL1 n)) f hf_memLp).1 h_tendsto_toLp
  exact ⟨f, (tendstoInMean_iff).2 ⟨h_memL1, hf_integrable, h_tendsto_norm⟩⟩

/-- On a finite measure space, a real-valued sequence converging in mean has a limit in
measure and is uniformly integrable, including a.e. strong measurability of the terms
and a uniform bound on their `L¹(μ)` seminorms. -/
private lemma tendstoInMean_yields_limit_in_measure_and_uniformIntegrable
    [IsFiniteMeasure μ] (fSeq : ℕ → Ω → ℝ) {f : Ω → ℝ} (h_mean : TendstoInMean μ fSeq f) :
    ∃ g : Ω → ℝ, TendstoInMeasure μ fSeq atTop g ∧ UniformIntegrable fSeq 1 μ := by
  have h_memL1 : ∀ n, Integrable (fSeq n) μ := h_mean.integrableSeq
  have hf_integrable : Integrable f μ := h_mean.integrable
  have h_tendsto_L1 :
      Tendsto (fun n ↦ eLpNorm (fSeq n - f) 1 μ) atTop (𝓝 0) := h_mean.tendsto_eLpNorm
  have h_memLpSeq : ∀ n, MemLp (fSeq n) 1 μ := fun n ↦ memLp_one_iff_integrable.2 (h_memL1 n)
  have hf_memLp : MemLp f 1 μ := memLp_one_iff_integrable.2 hf_integrable
  have h_unif : UnifIntegrable fSeq 1 μ :=
    unifIntegrable_of_tendsto_Lp le_rfl ENNReal.one_ne_top h_memLpSeq hf_memLp h_tendsto_L1
  have h_eventually_small :
      ∀ᶠ n in atTop, eLpNorm (fSeq n - f) 1 μ ≤ 1 := by
    exact (ENNReal.tendsto_nhds_zero.1 h_tendsto_L1) 1 zero_lt_one
  obtain ⟨N, hN_tail⟩ := Filter.eventually_atTop.mp h_eventually_small
  let Cprefix : NNReal := Finset.sum (Finset.range N) fun i ↦ (eLpNorm (fSeq i) 1 μ).toNNReal
  let Clim : NNReal := (1 : NNReal) + (eLpNorm f 1 μ).toNNReal
  have h_bound : ∀ n, eLpNorm (fSeq n) 1 μ ≤ max Cprefix Clim := by
    intro n
    by_cases hn : n < N
    · have h_mem : n ∈ Finset.range N := Finset.mem_range.2 hn
      have h_le : (eLpNorm (fSeq n) 1 μ).toNNReal ≤ max Cprefix Clim := by
        refine le_trans ?_ (le_max_left _ _)
        have h_prefix :
            (eLpNorm (fSeq n) 1 μ).toNNReal ≤
              Finset.sum (Finset.range N) fun i ↦ (eLpNorm (fSeq i) 1 μ).toNNReal := by
          let term : ℕ → NNReal := fun i ↦ (eLpNorm (fSeq i) 1 μ).toNNReal
          have h_prefix' : term n ≤ Finset.sum (Finset.range N) term := by
            exact Finset.single_le_sum (fun _ _ ↦ zero_le) h_mem
          simpa [term] using h_prefix'
        simpa [Cprefix] using h_prefix
      have h_eq :
          ((eLpNorm (fSeq n) 1 μ).toNNReal : ℝ≥0∞) = eLpNorm (fSeq n) 1 μ := by
        exact ENNReal.coe_toNNReal ((h_memLpSeq n).eLpNorm_lt_top).ne
      calc
        eLpNorm (fSeq n) 1 μ = ((eLpNorm (fSeq n) 1 μ).toNNReal : ℝ≥0∞) := h_eq.symm
        _ ≤ max Cprefix Clim := by
          exact_mod_cast h_le
    · have h_tail : eLpNorm (fSeq n - f) 1 μ ≤ 1 := hN_tail n (Nat.le_of_not_lt hn)
      have h_triangle :
          eLpNorm (fSeq n) 1 μ ≤ eLpNorm (fSeq n - f) 1 μ + eLpNorm f 1 μ := by
        simpa [sub_eq_add_neg, add_assoc] using
          (eLpNorm_add_le
            ((h_memL1 n).aestronglyMeasurable.sub hf_integrable.aestronglyMeasurable)
            hf_integrable.aestronglyMeasurable le_rfl :
            eLpNorm ((fSeq n - f) + f) 1 μ ≤
              eLpNorm (fSeq n - f) 1 μ + eLpNorm f 1 μ)
      calc
        eLpNorm (fSeq n) 1 μ ≤ eLpNorm (fSeq n - f) 1 μ + eLpNorm f 1 μ := h_triangle
        _ ≤ 1 + eLpNorm f 1 μ := add_le_add h_tail le_rfl
        _ = (Clim : ℝ≥0∞) := by
          simp [Clim, ENNReal.coe_add, ENNReal.coe_toNNReal hf_memLp.eLpNorm_lt_top.ne,
            add_comm]
        _ ≤ max Cprefix Clim := by
          exact_mod_cast le_max_right Cprefix Clim
  refine ⟨f, h_mean.tendstoInMeasure, ?_⟩
  exact ⟨fun n ↦ (h_memL1 n).aestronglyMeasurable, h_unif, ⟨max Cprefix Clim, h_bound⟩⟩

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
    let g : ℕ → Lp ℝ 1 μ := fun n ↦ (h_mean.memLpSeq n).toLp (fSeq n)
    have h_pairwise_eq :
        (fun n : ℕ × ℕ ↦ eLpNorm (⇑(g n.1) - ⇑(g n.2)) 1 μ) =
          fun n : ℕ × ℕ ↦ eLpNorm (fSeq n.1 - fSeq n.2) 1 μ := by
      funext n
      apply eLpNorm_congr_ae
      filter_upwards [h_mean.memLpSeq n.1 |>.coeFn_toLp, h_mean.memLpSeq n.2 |>.coeFn_toLp] with
        x hx₁ hx₂
      simp [g, hx₁, hx₂]
    have h_cauchy : CauchySeq g := h_mean.tendsto_toLp.cauchy_map
    simpa only [h_pairwise_eq] using (Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm g).1 h_cauchy
  tfae_have 2 → 1 := by
    intro h_cauchy
    exact exists_tendstoInMean_of_cauchy_eLpNorm fSeq h_memL1 h_cauchy
  tfae_have 1 → 3 := by
    rintro ⟨f, h_mean⟩
    exact tendstoInMean_yields_limit_in_measure_and_uniformIntegrable fSeq h_mean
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
