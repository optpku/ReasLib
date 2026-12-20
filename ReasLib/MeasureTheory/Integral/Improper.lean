/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Improper integrals on real intervals

Improper integrals are limits of interval integrals taken toward a finite endpoint
or toward infinity. The module defines one-sided and joint endpoint limits and
proves that changing the finite starting point of an integral to infinity changes
its value by the integral over the intervening segment.

For nonnegative functions, convergence is characterized by partial integrals along
any sequence of endpoints tending to infinity, and the limit is their supremum
over all upper endpoints. A comparison theorem uses an integrable majorant in the
improper sense. On the whole real line, the module relates the joint limit to
iterated limits and symmetric truncations.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 5.5.
-/

@[expose] public section

open Set Filter Real
open scoped BigOperators

/-- The function is Lebesgue integrable on every `[a, c]` with `c < b`, and its interval integrals from `a` converge to `l` as `c` approaches `b` from below. -/
def ImproperIntegral.Right (f : ℝ → ℝ) (a b l : ℝ) : Prop :=
  (∀ c, c < b → MeasureTheory.IntegrableOn f (Set.Icc a c)) ∧
    Tendsto (fun c : ℝ => ∫ x in a..c, f x) (nhdsWithin b (Set.Iio b)) (nhds l)

/-- The function is Lebesgue integrable on every `[a, c]`, and its interval integrals from `a` converge to `l` as `c` tends to `+∞`. -/
def ImproperIntegral.AtTop (f : ℝ → ℝ) (a l : ℝ) : Prop :=
  (∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c)) ∧
    Tendsto (fun c : ℝ => ∫ x in a..c, f x) atTop (nhds l)

/-- Convergence of an improper integral on `[a, b)`. -/
def ImproperIntegral.RightConverges (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ l, ImproperIntegral.Right f a b l

/-- Convergence of an improper integral on `[a, ∞)`. -/
def ImproperIntegral.AtTopConverges (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ l, ImproperIntegral.AtTop f a l

/-- extend local integrability on `(a, ∞)` to all right endpoints. -/
private lemma ImproperIntegral.integrableOn_Icc_all {f : ℝ → ℝ} {a b : ℝ}
    (hb : b > a) (hInt : ∀ c > a, MeasureTheory.IntegrableOn f (Set.Icc a c)) :
    ∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c) := by
  intro c
  by_cases hca : a < c
  · exact hInt c hca
  · have hca' : c ≤ a := le_of_not_gt hca
    have hcb : c ≤ b := le_trans hca' (le_of_lt hb)
    have hIntab : MeasureTheory.IntegrableOn f (Set.Icc a b) := hInt b hb
    exact (MeasureTheory.IntegrableOn.mono_set hIntab (by
      intro x hx
      exact ⟨hx.1, le_trans hx.2 hcb⟩))

/-- for large `c`, the interval integral from `a` to `c` splits at `b`. -/
lemma ImproperIntegral.eventually_integral_split {f : ℝ → ℝ} {a b : ℝ}
    (hb : b > a) (hInt : ∀ c > a, MeasureTheory.IntegrableOn f (Set.Icc a c)) :
    (fun c : ℝ => ∫ x in a..c, f x) =ᶠ[atTop]
      fun c => (∫ x in a..b, f x) + ∫ x in b..c, f x := by
  refine (eventuallyEq_of_mem (Ioi_mem_atTop b) ?_)
  intro c hc
  have hle_ab : a ≤ b := le_of_lt hb
  have hle_bc : b ≤ c := le_of_lt hc
  have hInt_ab :
      IntervalIntegrable f MeasureTheory.volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := MeasureTheory.volume) hle_ab).2
      (hInt b hb)
  have hInt_ac : MeasureTheory.IntegrableOn f (Set.Icc a c) :=
    hInt c (lt_trans hb hc)
  have hInt_bc :
      IntervalIntegrable f MeasureTheory.volume b c :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := MeasureTheory.volume) hle_bc).2
      (MeasureTheory.IntegrableOn.mono_set hInt_ac (by
        intro x hx
        exact ⟨(le_trans hle_ab hx.1), hx.2⟩))
  simpa using (intervalIntegral.integral_add_adjacent_intervals hInt_ab hInt_bc).symm

/-- convergence of the tail from `b` implies convergence from `a`. -/
lemma ImproperIntegral.atTop_of_tail {f : ℝ → ℝ} {a b l : ℝ}
    (hb : b > a) (hInt : ∀ c > a, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (hbConv : ImproperIntegral.AtTop f b l) :
    ImproperIntegral.AtTop f a ((∫ x in a..b, f x) + l) := by
  refine ⟨ImproperIntegral.integrableOn_Icc_all hb hInt, ?_⟩
  have hEq := ImproperIntegral.eventually_integral_split (f := f) (a := a) (b := b) hb hInt
  have hTend :
      Tendsto (fun c : ℝ => (∫ x in a..b, f x) + ∫ x in b..c, f x) atTop
        (nhds ((∫ x in a..b, f x) + l)) :=
    tendsto_const_nhds.add hbConv.2
  exact hTend.congr' hEq.symm

/-- convergence from `a` implies convergence of the tail from `b`. -/
lemma ImproperIntegral.atTop_tail_of {f : ℝ → ℝ} {a b l : ℝ}
    (hb : b > a) (hInt : ∀ c > a, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (ha : ImproperIntegral.AtTop f a l) :
    ImproperIntegral.AtTop f b (l - ∫ x in a..b, f x) := by
  refine ⟨?hIntb, ?hTend⟩
  · have hInta : ∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c) := ha.1
    have hIntab : MeasureTheory.IntegrableOn f (Set.Icc a b) := hInta b
    intro c
    by_cases hbc : b < c
    · have hIntac : MeasureTheory.IntegrableOn f (Set.Icc a c) := hInta c
      exact (MeasureTheory.IntegrableOn.mono_set hIntac (by
        intro x hx
        exact ⟨(le_trans (le_of_lt hb) hx.1), hx.2⟩))
    · have hcb : c ≤ b := le_of_not_gt hbc
      exact (MeasureTheory.IntegrableOn.mono_set hIntab (by
        intro x hx
        exact ⟨(le_trans (le_of_lt hb) hx.1), le_trans hx.2 hcb⟩))
  · have hEq :
        (fun c : ℝ => ∫ x in b..c, f x) =ᶠ[atTop]
          fun c => (∫ x in a..c, f x) - ∫ x in a..b, f x := by
      refine (eventuallyEq_of_mem (Ioi_mem_atTop b) ?_)
      intro c hc
      have hle_ab : a ≤ b := le_of_lt hb
      have hle_bc : b ≤ c := le_of_lt hc
      have hInt_ab :
          IntervalIntegrable f MeasureTheory.volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := MeasureTheory.volume) hle_ab).2
          (hInt b hb)
      have hInt_ac : MeasureTheory.IntegrableOn f (Set.Icc a c) :=
        hInt c (lt_trans hb hc)
      have hInt_bc :
          IntervalIntegrable f MeasureTheory.volume b c :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := MeasureTheory.volume) hle_bc).2
          (MeasureTheory.IntegrableOn.mono_set hInt_ac (by
            intro x hx
            exact ⟨(le_trans hle_ab hx.1), hx.2⟩))
      have hEq' :
          (∫ x in a..b, f x) + ∫ x in b..c, f x = ∫ x in a..c, f x :=
        intervalIntegral.integral_add_adjacent_intervals hInt_ab hInt_bc
      linarith
    have hTend' :
        Tendsto (fun c : ℝ => (∫ x in a..c, f x) - ∫ x in a..b, f x) atTop
          (nhds (l - ∫ x in a..b, f x)) :=
      ha.2.sub tendsto_const_nhds
    exact hTend'.congr' hEq.symm

/-- If `f : [a, ∞) → ℝ` is Lebesgue integrable on every
`[a, c]` with `c > a`, then for any `b > a` the improper integral `∫ b^∞ f`
converges if and only if `∫ a^∞ f` converges, and in the convergent case
`∫ a^∞ f = ∫ a..b, f + ∫ b^∞ f`. -/
theorem ImproperIntegral.tail_convergence {f : ℝ → ℝ} {a b : ℝ}
    (hb : b > a) (hInt : ∀ c > a, MeasureTheory.IntegrableOn f (Set.Icc a c)) :
    ImproperIntegral.AtTopConverges f b ↔ ImproperIntegral.AtTopConverges f a :=
by
  constructor
  · intro hbConv
    rcases hbConv with ⟨l, hl⟩
    refine ⟨(∫ x in a..b, f x) + l, ?_⟩
    exact ImproperIntegral.atTop_of_tail (f := f) (a := a) (b := b) hb hInt hl
  · intro haConv
    rcases haConv with ⟨l, hl⟩
    refine ⟨l - ∫ x in a..b, f x, ?_⟩
    exact ImproperIntegral.atTop_tail_of (f := f) (a := a) (b := b) hb hInt hl

/-- For `b > a` and a function integrable on every `[a, c]` with `c > a`, convergent improper integrals with values `l₁` from `a` and `l₂` from `b` satisfy `l₁ = (∫ x in a..b, f x) + l₂`. -/
theorem ImproperIntegral.tail_value {f : ℝ → ℝ} {a b l₁ l₂ : ℝ}
    (hb : b > a) (hInt : ∀ c > a, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (ha : ImproperIntegral.AtTop f a l₁) (hbConv : ImproperIntegral.AtTop f b l₂) :
    l₁ = (∫ x in a..b, f x) + l₂ :=
by
  have ha' :
      ImproperIntegral.AtTop f a ((∫ x in a..b, f x) + l₂) :=
    ImproperIntegral.atTop_of_tail (f := f) (a := a) (b := b) hb hInt hbConv
  exact tendsto_nhds_unique ha.2 ha'.2

/-- partial integrals are monotone in the upper bound for nonnegative `f`. -/
lemma intervalIntegral.mono_upper_of_nonneg {f : ℝ → ℝ} {a s t : ℝ}
    (hInt : ∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (hpos : ∀ x, a ≤ x → 0 ≤ f x)
    (has : a ≤ s) (hst : s ≤ t) :
    ∫ x in a..s, f x ≤ ∫ x in a..t, f x := by
  have hat : a ≤ t := le_trans has hst
  have hInt_at :
      IntervalIntegrable f MeasureTheory.volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := MeasureTheory.volume) hat).2 (hInt t)
  have hnonneg :
      0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc a t)] f := by
    refine MeasureTheory.ae_restrict_of_forall_mem (μ := MeasureTheory.volume)
      (measurableSet_Ioc) ?_
    intro x hx
    exact hpos x (le_of_lt hx.1)
  simpa using
    (intervalIntegral.integral_mono_interval (a := a) (b := s) (c := a) (d := t)
      (hca := le_rfl) (hab := has) (hbd := hst) hnonneg hInt_at)

/-- `t ↦ ∫ a..max t a f` is monotone. -/
lemma intervalIntegral.monotone_integral_max {f : ℝ → ℝ} {a : ℝ}
    (hInt : ∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (hpos : ∀ x, a ≤ x → 0 ≤ f x) :
    Monotone (fun t : ℝ => ∫ x in a..max t a, f x) := by
  intro s t hst
  have has : a ≤ max s a := le_max_right _ _
  have hst' : max s a ≤ max t a := max_le_max hst le_rfl
  exact intervalIntegral.mono_upper_of_nonneg (f := f) (a := a)
    (hInt := hInt) (hpos := hpos) has hst'

/-- max-truncated partial integrals tend to the improper integral value. -/
private lemma ImproperIntegral.tendsto_integral_max {f : ℝ → ℝ} {a l : ℝ}
    (hconv : ImproperIntegral.AtTop f a l) :
    Tendsto (fun t : ℝ => ∫ x in a..max t a, f x) atTop (nhds l) := by
  have hEq :
      (fun t : ℝ => ∫ x in a..max t a, f x) =ᶠ[atTop]
        fun t => ∫ x in a..t, f x := by
    refine (eventuallyEq_of_mem (Ioi_mem_atTop a) ?_)
    intro t ht
    have ht' : a ≤ t := le_of_lt (by simpa using ht)
    simp [max_eq_left ht']
  exact hconv.2.congr' hEq.symm

/-- range of the max-truncated integral matches the image over `t ≥ a`. -/
private lemma ImproperIntegral.range_integral_max_eq_image {f : ℝ → ℝ} {a : ℝ} :
    Set.range (fun t : ℝ => ∫ x in a..max t a, f x) =
      (fun t : ℝ => ∫ x in a..t, f x) '' {t : ℝ | a ≤ t} := by
  ext y; constructor
  · rintro ⟨t, rfl⟩
    refine ⟨max t a, ?_, rfl⟩
    exact le_max_right t a
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ?_⟩
    have ht' : a ≤ t := by simpa using ht
    simp [max_eq_left ht']

/-- composing with a sequence tending to `∞` preserves the limit. -/
private lemma ImproperIntegral.tendsto_integral_comp_seq {f : ℝ → ℝ} {a l : ℝ} {x : ℕ → ℝ}
    (hconv : ImproperIntegral.AtTop f a l) (hx : Tendsto x atTop atTop) :
    Tendsto (fun n => ∫ t in a..x n, f t) atTop (nhds l) :=
  hconv.2.comp hx

/-- For a nonnegative function integrable on every `[a, c]` whose improper integral converges to `l`, the value `l` is the supremum of its partial integrals over upper endpoints at least `a`. Sampling along any sequence tending to `+∞` preserves this limit. -/
theorem ImproperIntegral.nonneg_sup_and_seq {f : ℝ → ℝ} {a l : ℝ}
    (hInt : ∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (hpos : ∀ x, a ≤ x → 0 ≤ f x)
    (hconv : ImproperIntegral.AtTop f a l) :
    l = sSup ((fun t : ℝ => ∫ x in a..t, f x) '' {t : ℝ | a ≤ t}) ∧
      ∀ x : ℕ → ℝ,
        Tendsto x atTop atTop →
          (ImproperIntegral.AtTop f a l ↔
            Tendsto (fun n => ∫ t in a..x n, f t) atTop (nhds l)) :=
by
  let g : ℝ → ℝ := fun t => ∫ x in a..max t a, f x
  have hmono : Monotone g :=
    intervalIntegral.monotone_integral_max (f := f) (a := a) hInt hpos
  have hTend : Tendsto g atTop (nhds l) :=
    ImproperIntegral.tendsto_integral_max (f := f) (a := a) hconv
  have hIsLUB : IsLUB (Set.range g) l :=
    isLUB_of_tendsto_atTop hmono hTend
  have hRange :
      Set.range g =
        (fun t : ℝ => ∫ x in a..t, f x) '' {t : ℝ | a ≤ t} := by
    simpa [g] using (ImproperIntegral.range_integral_max_eq_image (f := f) (a := a))
  refine ⟨?_, ?_⟩
  · have hne : (Set.range g).Nonempty := ⟨g a, ⟨a, rfl⟩⟩
    simpa [hRange] using (hIsLUB.csSup_eq hne).symm
  · intro x hx
    constructor
    · intro _
      exact ImproperIntegral.tendsto_integral_comp_seq (f := f) (a := a) (l := l) hconv hx
    · intro _
      exact hconv

/-- comparison bound implies `g` is nonnegative on `[a, ∞)`. -/
private lemma ImproperIntegral.comparison_nonneg_g {a : ℝ} {f g : ℝ → ℝ}
    (hbound : ∀ x, a ≤ x → |f x| ≤ g x) :
    ∀ x, a ≤ x → 0 ≤ g x := by
  intro x hx
  exact le_trans (abs_nonneg _) (hbound x hx)

/-- difference of partial integrals is the tail integral. -/
private lemma ImproperIntegral.integral_diff_eq_interval {a b c : ℝ} {f : ℝ → ℝ}
    (hIntf : ∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (hb : a ≤ b) (hbc : b ≤ c) :
    (∫ x in a..c, f x) - (∫ x in a..b, f x) = ∫ x in b..c, f x := by
  have hInt_ac : MeasureTheory.IntegrableOn f (Set.Icc a c) := hIntf c
  have hInt_bc : MeasureTheory.IntegrableOn f (Set.Icc b c) := by
    refine MeasureTheory.IntegrableOn.mono_set hInt_ac ?_
    intro x hx
    exact ⟨le_trans hb hx.1, hx.2⟩
  have hInt_ab :
      IntervalIntegrable f MeasureTheory.volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := MeasureTheory.volume) hb).2 (hIntf b)
  have hInt_bc' :
      IntervalIntegrable f MeasureTheory.volume b c :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := MeasureTheory.volume) hbc).2 hInt_bc
  have hEq := intervalIntegral.integral_add_adjacent_intervals hInt_ab hInt_bc'
  linarith

/-- domination by `g` bounds absolute interval integrals. -/
private lemma ImproperIntegral.abs_integral_le_of_bound {a : ℝ} {f g : ℝ → ℝ}
    (hIntg : ∀ c, MeasureTheory.IntegrableOn g (Set.Icc a c))
    (hbound : ∀ x, a ≤ x → |f x| ≤ g x) :
    ∀ {c}, a ≤ c → |∫ x in a..c, f x| ≤ ∫ x in a..c, g x := by
  intro c hc
  have hIntg' :
      IntervalIntegrable g MeasureTheory.volume a c :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := MeasureTheory.volume) hc).2 (hIntg c)
  have hbound_ae :
      ∀ᵐ t ∂(MeasureTheory.volume), t ∈ Set.Ioc a c → ‖f t‖ ≤ g t := by
    refine Filter.Eventually.of_forall ?_
    intro t ht
    have ht' : a ≤ t := le_of_lt ht.1
    simpa [Real.norm_eq_abs] using (hbound t ht')
  have hle :
      ‖∫ x in a..c, f x‖ ≤ ∫ x in a..c, g x := by
    simpa using
      (intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) (a := a) (b := c)
        (f := f) (g := g) hc hbound_ae hIntg')
  simpa [Real.norm_eq_abs] using hle

/-- difference of partial integrals is controlled by `g`. -/
private lemma ImproperIntegral.abs_integral_diff_le {a : ℝ} {f g : ℝ → ℝ}
    (hIntf : ∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (hIntg : ∀ c, MeasureTheory.IntegrableOn g (Set.Icc a c))
    (hbound : ∀ x, a ≤ x → |f x| ≤ g x) :
    ∀ {b c}, a ≤ b → b ≤ c →
      |(∫ x in a..c, f x) - (∫ x in a..b, f x)| ≤ ∫ x in b..c, g x := by
  intro b c hb hbc
  have hEq :
      (∫ x in a..c, f x) - (∫ x in a..b, f x) = ∫ x in b..c, f x :=
    ImproperIntegral.integral_diff_eq_interval (hIntf := hIntf) hb hbc
  have hbound_b : ∀ x, b ≤ x → |f x| ≤ g x := by
    intro x hx
    exact hbound x (le_trans hb hx)
  have hIntg_b : ∀ d, MeasureTheory.IntegrableOn g (Set.Icc b d) := by
    intro d
    have hInt_ad : MeasureTheory.IntegrableOn g (Set.Icc a d) := hIntg d
    exact MeasureTheory.IntegrableOn.mono_set hInt_ad (by
      intro x hx
      exact ⟨le_trans hb hx.1, hx.2⟩)
  have hle := ImproperIntegral.abs_integral_le_of_bound (a := b) (f := f) (g := g) hIntg_b hbound_b (c := c) hbc
  simpa [hEq] using hle

/-- dominated partial integrals form a Cauchy filter. -/
private lemma ImproperIntegral.cauchy_partial_integrals_of_comparison {a : ℝ} {f g : ℝ → ℝ} {lg : ℝ}
    (hIntf : ∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (hIntg : ∀ c, MeasureTheory.IntegrableOn g (Set.Icc a c))
    (hbound : ∀ x, a ≤ x → |f x| ≤ g x)
    (hconv : ImproperIntegral.AtTop g a lg) :
    Cauchy (Filter.map (fun c : ℝ => ∫ x in a..c, f x) atTop) := by
  let F : ℝ → ℝ := fun c => ∫ x in a..c, f x
  let G : ℝ → ℝ := fun c => ∫ x in a..c, g x
  have hG : Tendsto G atTop (nhds lg) := hconv.2
  have hGdiff :
      Tendsto (fun p : ℝ × ℝ => G p.1 - G p.2) (atTop ×ˢ atTop) (nhds (lg - lg)) :=
    (hG.comp tendsto_fst).sub (hG.comp tendsto_snd)
  have hGabs :
      Tendsto (fun p : ℝ × ℝ => |G p.1 - G p.2|) (atTop ×ˢ atTop) (nhds 0) := by
    simpa using hGdiff.abs
  have hFle :
      (fun p : ℝ × ℝ => |F p.1 - F p.2|) ≤ᶠ[atTop ×ˢ atTop]
        fun p => |G p.1 - G p.2| := by
    have hmem : (Set.Ioi a : Set ℝ) ∈ (atTop : Filter ℝ) := Ioi_mem_atTop a
    have hmem_prod :
        (Set.Ioi a ×ˢ Set.Ioi a : Set (ℝ × ℝ)) ∈
          (atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ) :=
      Filter.prod_mem_prod hmem hmem
    have hEv : ∀ᶠ p in atTop ×ˢ atTop, a ≤ p.1 ∧ a ≤ p.2 := by
      refine eventually_of_mem hmem_prod ?_
      intro p hp
      exact ⟨le_of_lt hp.1, le_of_lt hp.2⟩
    refine hEv.mono ?_
    intro p hp
    have hp1 : a ≤ p.1 := hp.1
    have hp2 : a ≤ p.2 := hp.2
    have hposg : ∀ x, a ≤ x → 0 ≤ g x :=
      ImproperIntegral.comparison_nonneg_g (f := f) (g := g) hbound
    cases le_total p.1 p.2 with
    | inl h12 =>
        have hdiff :
            |F p.2 - F p.1| ≤ ∫ x in p.1..p.2, g x := by
          simpa [F] using
            (ImproperIntegral.abs_integral_diff_le (hIntf := hIntf) (hIntg := hIntg) (hbound := hbound)
              (b := p.1) (c := p.2) hp1 h12)
        have hEq :
            G p.2 - G p.1 = ∫ x in p.1..p.2, g x := by
          simpa [G] using
            (ImproperIntegral.integral_diff_eq_interval (hIntf := hIntg) (b := p.1) (c := p.2) (a := a) hp1 h12)
        have hnonneg : 0 ≤ ∫ x in p.1..p.2, g x := by
          refine intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (a := p.1) (b := p.2)
            h12 ?_
          intro x hx
          exact hposg x (le_trans hp1 hx.1)
        have hEqAbs : |G p.1 - G p.2| = ∫ x in p.1..p.2, g x := by
          have : |G p.2 - G p.1| = ∫ x in p.1..p.2, g x := by
            simp [hEq, abs_of_nonneg hnonneg]
          simpa [abs_sub_comm] using this
        simpa [abs_sub_comm, hEqAbs.symm] using hdiff
    | inr h21 =>
        have hdiff :
            |F p.1 - F p.2| ≤ ∫ x in p.2..p.1, g x := by
          simpa [F, abs_sub_comm] using
            (ImproperIntegral.abs_integral_diff_le (hIntf := hIntf) (hIntg := hIntg) (hbound := hbound)
              (b := p.2) (c := p.1) hp2 h21)
        have hEq :
            G p.1 - G p.2 = ∫ x in p.2..p.1, g x := by
          simpa [G] using
            (ImproperIntegral.integral_diff_eq_interval (hIntf := hIntg) (b := p.2) (c := p.1) (a := a) hp2 h21)
        have hnonneg : 0 ≤ ∫ x in p.2..p.1, g x := by
          refine intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (a := p.2) (b := p.1)
            h21 ?_
          intro x hx
          exact hposg x (le_trans hp2 hx.1)
        have hEqAbs : |G p.1 - G p.2| = ∫ x in p.2..p.1, g x := by
          simp [hEq, abs_of_nonneg hnonneg]
        exact hdiff.trans_eq hEqAbs.symm
  have hLower :
      (fun p : ℝ × ℝ => -|G p.1 - G p.2|) ≤ᶠ[atTop ×ˢ atTop]
        fun p => F p.1 - F p.2 := by
    refine hFle.mono ?_
    intro p hp
    exact (abs_le.mp hp).1
  have hUpper :
      (fun p : ℝ × ℝ => F p.1 - F p.2) ≤ᶠ[atTop ×ˢ atTop]
        fun p => |G p.1 - G p.2| := by
    refine hFle.mono ?_
    intro p hp
    exact (abs_le.mp hp).2
  have hDiff :
      Tendsto (fun p : ℝ × ℝ => F p.1 - F p.2) (atTop ×ˢ atTop) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hGabs.neg) hGabs hLower hUpper
  refine (IsUniformAddGroup.cauchy_map_iff_tendsto (𝓕 := atTop) (f := F)).2 ?_
  exact ⟨by infer_instance, hDiff⟩

/-- pass eventual absolute bounds to the limit. -/
private lemma ImproperIntegral.limit_abs_le {F G : ℝ → ℝ} {lf lg : ℝ}
    (hF : Tendsto F atTop (nhds lf))
    (hG : Tendsto G atTop (nhds lg))
    (hbound : ∀ᶠ x in atTop, |F x| ≤ G x) :
    |lf| ≤ lg := by
  have hFabs : Tendsto (fun x => |F x|) atTop (nhds |lf|) := hF.abs
  exact tendsto_le_of_eventuallyLE hFabs hG hbound

/-- Let
`f g : [a, ∞) → ℝ` be Lebesgue integrable on every `[a, b]` with `b > a` and
assume `|f x| ≤ g x` for all `x ≥ a`.
(i) If `∫ a^∞ g` converges, then `∫ a^∞ f` converges and
`|∫ a^∞ f| ≤ ∫ a^∞ g`.
(ii) If `∫ a^∞ f` diverges, then `∫ a^∞ g` diverges. -/
theorem ImproperIntegral.comparison {a : ℝ} {f g : ℝ → ℝ}
    (hIntf : ∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (hIntg : ∀ c, MeasureTheory.IntegrableOn g (Set.Icc a c))
    (hbound : ∀ x, a ≤ x → |f x| ≤ g x) :
    (∀ {lg : ℝ}, ImproperIntegral.AtTop g a lg →
      ∃ lf : ℝ, ImproperIntegral.AtTop f a lf ∧ |lf| ≤ lg) ∧
      (¬ ImproperIntegral.AtTopConverges f a → ¬ ImproperIntegral.AtTopConverges g a) :=
by
  have h1 :
      ∀ {lg : ℝ}, ImproperIntegral.AtTop g a lg →
        ∃ lf : ℝ, ImproperIntegral.AtTop f a lf ∧ |lf| ≤ lg := by
    intro lg hconv
    let F : ℝ → ℝ := fun c => ∫ x in a..c, f x
    let G : ℝ → ℝ := fun c => ∫ x in a..c, g x
    have hCauchy :
        Cauchy (Filter.map (fun c : ℝ => ∫ x in a..c, f x) atTop) :=
      ImproperIntegral.cauchy_partial_integrals_of_comparison (hIntf := hIntf) (hIntg := hIntg)
        (hbound := hbound) hconv
    have hExists : ∃ lf, Tendsto F atTop (nhds lf) :=
      (cauchy_map_iff_exists_tendsto (l := atTop) (f := F)).1 hCauchy
    rcases hExists with ⟨lf, hF⟩
    have hF' : Tendsto (fun c : ℝ => ∫ x in a..c, f x) atTop (nhds lf) := by
      simpa [F] using hF
    have hFle : ∀ᶠ x in atTop, |F x| ≤ G x := by
      refine (eventually_of_mem (Ioi_mem_atTop a) ?_)
      intro x hx
      have hx' : a ≤ x := le_of_lt hx
      simpa [F, G] using
        (ImproperIntegral.abs_integral_le_of_bound (a := a) (f := f) (g := g) hIntg hbound (c := x) hx')
    have hAbs : |lf| ≤ lg :=
      ImproperIntegral.limit_abs_le (F := F) (G := G) (lf := lf) (lg := lg) hF hconv.2 hFle
    refine ⟨lf, ?_, hAbs⟩
    exact ⟨hIntf, hF'⟩
  refine ⟨h1, ?_⟩
  intro hdiv hconv
  rcases hconv with ⟨lg, hlg⟩
  rcases (h1 hlg) with ⟨lf, hlf, _⟩
  exact hdiv ⟨lf, hlf⟩

/-- The function is Lebesgue integrable on every closed subinterval strictly inside `(a, b)`, and its interval integrals converge jointly to `l` as the lower endpoint approaches `a` from above and the upper endpoint approaches `b` from below. -/
def ImproperIntegral.OpenInterval (f : ℝ → ℝ) (a b l : ℝ) : Prop :=
  (∀ ⦃c d⦄, a < c → c < d → d < b → MeasureTheory.IntegrableOn f (Set.Icc c d)) ∧
    Tendsto (fun p : ℝ × ℝ => ∫ x in p.1..p.2, f x)
      (nhdsWithin a (Set.Ioi a) ×ˢ nhdsWithin b (Set.Iio b)) (nhds l)

/-- The function is Lebesgue integrable on every closed bounded interval, and its interval integrals converge jointly to `l` as the lower endpoint tends to `-∞` and the upper endpoint tends to `+∞` independently. -/
def ImproperIntegral.RealLine (f : ℝ → ℝ) (l : ℝ) : Prop :=
  (∀ a b : ℝ, MeasureTheory.IntegrableOn f (Set.Icc a b)) ∧
    Tendsto (fun p : ℝ × ℝ => ∫ x in p.1..p.2, f x) (Filter.atBot ×ˢ Filter.atTop) (nhds l)

/-- integrability on all closed intervals implies interval integrability. -/
lemma intervalIntegral.intervalIntegrable_of_integrableOn_Icc_all {f : ℝ → ℝ}
    (hInt : ∀ a b : ℝ, MeasureTheory.IntegrableOn f (Set.Icc a b)) (a b : ℝ) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  by_cases hab : a ≤ b
  · exact
      (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := MeasureTheory.volume) hab).2
        (hInt a b)
  · have hba : b ≤ a := le_of_not_ge hab
    have hba' :
        IntervalIntegrable f MeasureTheory.volume b a :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := MeasureTheory.volume) hba).2
        (hInt b a)
    exact hba'.symm

/-- express an interval integral via the basepoint `0`. -/
lemma ImproperIntegral.integral_eq_sub_base {f : ℝ → ℝ}
    (hInt : ∀ a b : ℝ, MeasureTheory.IntegrableOn f (Set.Icc a b)) (a b : ℝ) :
    (∫ x in a..b, f x) = (∫ x in 0..b, f x) - (∫ x in 0..a, f x) := by
  have hInt0a : IntervalIntegrable f MeasureTheory.volume 0 a :=
    intervalIntegral.intervalIntegrable_of_integrableOn_Icc_all hInt 0 a
  have hIntab : IntervalIntegrable f MeasureTheory.volume a b :=
    intervalIntegral.intervalIntegrable_of_integrableOn_Icc_all hInt a b
  have hEq :
      (∫ x in 0..a, f x) + ∫ x in a..b, f x = ∫ x in 0..b, f x :=
    intervalIntegral.integral_add_adjacent_intervals hInt0a hIntab
  linarith

/-- convergence of base integrals at `-∞` gives left partial limits. -/
lemma ImproperIntegral.tendsto_intervalIntegral_atBot_of_base {f : ℝ → ℝ}
    (hInt : ∀ a b : ℝ, MeasureTheory.IntegrableOn f (Set.Icc a b)) {Lminus : ℝ}
    (hbot : Tendsto (fun t : ℝ => ∫ x in 0..t, f x) atBot (nhds Lminus)) (b : ℝ) :
    Tendsto (fun a : ℝ => ∫ x in a..b, f x) atBot (nhds ((∫ x in 0..b, f x) - Lminus)) := by
  have hEq :
      (fun a : ℝ => ∫ x in a..b, f x) =ᶠ[atBot]
        fun a => (∫ x in 0..b, f x) - (∫ x in 0..a, f x) := by
    refine Filter.Eventually.of_forall ?_
    intro a
    simpa using ImproperIntegral.integral_eq_sub_base (f := f) hInt a b
  have hconst :
      Tendsto (fun _ : ℝ => ∫ x in 0..b, f x) atBot (nhds (∫ x in 0..b, f x)) :=
    tendsto_const_nhds
  have hsub := hconst.sub hbot
  exact hsub.congr' hEq.symm

/-- base limits at `±∞` yield the two-variable limit. -/
lemma ImproperIntegral.tendsto_intervalIntegral_atBot_atTop_of_base {f : ℝ → ℝ}
    (hInt : ∀ a b : ℝ, MeasureTheory.IntegrableOn f (Set.Icc a b))
    {Lminus Lplus : ℝ}
    (hbot : Tendsto (fun t : ℝ => ∫ x in 0..t, f x) atBot (nhds Lminus))
    (htop : Tendsto (fun t : ℝ => ∫ x in 0..t, f x) atTop (nhds Lplus)) :
    Tendsto (fun p : ℝ × ℝ => ∫ x in p.1..p.2, f x) (Filter.atBot ×ˢ Filter.atTop)
      (nhds (Lplus - Lminus)) := by
  have hEq :
      (fun p : ℝ × ℝ => ∫ x in p.1..p.2, f x) =ᶠ[Filter.atBot ×ˢ Filter.atTop]
        fun p => (∫ x in 0..p.2, f x) - (∫ x in 0..p.1, f x) := by
    refine Filter.Eventually.of_forall ?_
    intro p
    simpa using ImproperIntegral.integral_eq_sub_base (f := f) hInt p.1 p.2
  have hsnd :
      Tendsto (fun p : ℝ × ℝ => ∫ x in 0..p.2, f x) (Filter.atBot ×ˢ Filter.atTop)
        (nhds Lplus) :=
    htop.comp tendsto_snd
  have hfst :
      Tendsto (fun p : ℝ × ℝ => ∫ x in 0..p.1, f x) (Filter.atBot ×ˢ Filter.atTop)
        (nhds Lminus) :=
    hbot.comp tendsto_fst
  have hsub := hsnd.sub hfst
  exact hsub.congr' hEq.symm

/-- If `f : ℝ → ℝ` is Lebesgue integrable on every bounded
interval `[a, b]`, then the iterated limits
`lim_{a → -∞} lim_{b → ∞} ∫_{a}^{b} f` and
`lim_{b → ∞} lim_{a → -∞} ∫_{a}^{b} f` converge together and have the same
value. If either iterated limit exists, then the improper integral over the
whole line converges to the same value and agrees with the limit of the
symmetric integrals `∫_{-a}^{a} f` as `a → ∞`. -/
theorem ImproperIntegral.iterated_limits_symm {f : ℝ → ℝ}
    (hInt : ∀ a b : ℝ, MeasureTheory.IntegrableOn f (Set.Icc a b)) :
    ((∃ g l,
        (∀ a, Tendsto (fun b : ℝ => ∫ x in a..b, f x) atTop (nhds (g a))) ∧
        Tendsto g atBot (nhds l)) ↔
      (∃ h l,
        (∀ b, Tendsto (fun a : ℝ => ∫ x in a..b, f x) atBot (nhds (h b))) ∧
        Tendsto h atTop (nhds l)))
    ∧
      (∀ g h l₁ l₂,
        (∀ a, Tendsto (fun b : ℝ => ∫ x in a..b, f x) atTop (nhds (g a))) →
        Tendsto g atBot (nhds l₁) →
        (∀ b, Tendsto (fun a : ℝ => ∫ x in a..b, f x) atBot (nhds (h b))) →
        Tendsto h atTop (nhds l₂) →
        l₁ = l₂)
    ∧
      ((∃ g l,
        (∀ a, Tendsto (fun b : ℝ => ∫ x in a..b, f x) atTop (nhds (g a))) ∧
        Tendsto g atBot (nhds l)) →
        ∃ l,
          ImproperIntegral.RealLine f l ∧
            Tendsto (fun a : ℝ => ∫ x in (-a)..a, f x) atTop (nhds l)) :=
by
  classical
  let F : ℝ → ℝ := fun t => ∫ x in 0..t, f x
  have hEqInt : ∀ a b, ∫ x in a..b, f x = F b - F a := by
    intro a b
    simpa [F] using ImproperIntegral.integral_eq_sub_base (f := f) hInt a b
  have hF0 : F 0 = 0 := by simp [F]
  refine ⟨?hEquiv, ?hUnique, ?hSymm⟩
  · constructor
    · intro hR
      rcases hR with ⟨g, l, hg, hglim⟩
      let Lplus : ℝ := g 0
      have hTop : Tendsto F atTop (nhds Lplus) := by
        simpa [F, Lplus] using hg 0
      have hg_eq : ∀ a, g a = Lplus - F a := by
        intro a
        have h1 : Tendsto (fun b => F b - F a) atTop (nhds (g a)) := by
          simpa [hEqInt] using hg a
        have h2 : Tendsto (fun b => F b - F a) atTop (nhds (Lplus - F a)) :=
          hTop.sub tendsto_const_nhds
        exact tendsto_nhds_unique h1 h2
      have hglim' : Tendsto (fun a => Lplus - F a) atBot (nhds l) := by
        have hEq : (fun a => g a) = fun a => Lplus - F a := by
          funext a
          exact hg_eq a
        simpa [hEq] using hglim
      let Lminus : ℝ := Lplus - l
      have hbot : Tendsto F atBot (nhds Lminus) := by
        have hconst : Tendsto (fun _ : ℝ => Lplus) atBot (nhds Lplus) := tendsto_const_nhds
        have h := (hconst.sub hglim')
        have hfun : (fun a => Lplus - (Lplus - F a)) = fun a => F a := by
          funext a
          ring
        simpa [Lminus, hfun] using h
      let h : ℝ → ℝ := fun b => F b - Lminus
      have hhlim : ∀ b, Tendsto (fun a : ℝ => ∫ x in a..b, f x) atBot (nhds (h b)) := by
        intro b
        have htemp :=
          ImproperIntegral.tendsto_intervalIntegral_atBot_of_base (f := f) hInt (b := b) hbot
        simpa [h, F, Lminus] using htemp
      have hhtend : Tendsto h atTop (nhds l) := by
        have htemp : Tendsto (fun b => F b - Lminus) atTop (nhds (Lplus - Lminus)) :=
          hTop.sub tendsto_const_nhds
        have hval : Lplus - Lminus = l := by
          simp [Lminus]
        simpa [h, hval] using htemp
      exact ⟨h, l, hhlim, hhtend⟩
    · intro hL
      rcases hL with ⟨h, l, hh, hhtend⟩
      have hh0 : Tendsto (fun a : ℝ => ∫ x in a..(0 : ℝ), f x) atBot (nhds (h 0)) := hh 0
      have hh0' : Tendsto (fun a : ℝ => -F a) atBot (nhds (h 0)) := by
        simpa [hEqInt, hF0] using hh0
      let Lminus : ℝ := -h 0
      have hbot : Tendsto F atBot (nhds Lminus) := by
        have hconst :
            Tendsto (fun _ : ℝ => (0 : ℝ)) atBot (nhds (0 : ℝ)) := tendsto_const_nhds
        have h := (hconst.sub hh0')
        have hfun : (fun a => (0 : ℝ) - (-F a)) = fun a => F a := by
          funext a
          ring
        simpa [Lminus, hfun] using h
      have hh_eq : ∀ b, h b = F b - Lminus := by
        intro b
        have h1 : Tendsto (fun a : ℝ => ∫ x in a..b, f x) atBot (nhds (h b)) := hh b
        have h2 :
            Tendsto (fun a : ℝ => ∫ x in a..b, f x) atBot (nhds (F b - Lminus)) := by
          have h2' :=
            ImproperIntegral.tendsto_intervalIntegral_atBot_of_base (f := f) hInt (b := b) hbot
          simpa [F] using h2'
        exact tendsto_nhds_unique h1 h2
      have hhtend' : Tendsto (fun b => F b - Lminus) atTop (nhds l) := by
        have hEq : (fun b => h b) = fun b => F b - Lminus := by
          funext b
          exact hh_eq b
        simpa [hEq] using hhtend
      let Lplus : ℝ := Lminus + l
      have hTop : Tendsto F atTop (nhds Lplus) := by
        have hconst : Tendsto (fun _ : ℝ => Lminus) atTop (nhds Lminus) := tendsto_const_nhds
        have htemp := (hconst.add hhtend')
        have hfun : (fun b => Lminus + (F b - Lminus)) = fun b => F b := by
          funext b
          ring
        simpa [Lplus, hfun] using htemp
      let g : ℝ → ℝ := fun a => Lplus - F a
      have hg : ∀ a, Tendsto (fun b : ℝ => ∫ x in a..b, f x) atTop (nhds (g a)) := by
        intro a
        have htemp : Tendsto (fun b => F b - F a) atTop (nhds (Lplus - F a)) :=
          hTop.sub tendsto_const_nhds
        simpa [g, hEqInt] using htemp
      have hglim : Tendsto g atBot (nhds l) := by
        have hconst : Tendsto (fun _ : ℝ => Lplus) atBot (nhds Lplus) := tendsto_const_nhds
        have htemp : Tendsto (fun a => Lplus - F a) atBot (nhds (Lplus - Lminus)) :=
          hconst.sub hbot
        have hval : Lplus - Lminus = l := by
          simp [Lplus]
        simpa [g, hval] using htemp
      exact ⟨g, l, hg, hglim⟩
  · intro g h l₁ l₂ hg hglim hh hhtend
    let Lplus : ℝ := g 0
    have hTop : Tendsto F atTop (nhds Lplus) := by
      simpa [F, Lplus] using hg 0
    have hg_eq : ∀ a, g a = Lplus - F a := by
      intro a
      have h1 : Tendsto (fun b => F b - F a) atTop (nhds (g a)) := by
        simpa [hEqInt] using hg a
      have h2 : Tendsto (fun b => F b - F a) atTop (nhds (Lplus - F a)) :=
        hTop.sub tendsto_const_nhds
      exact tendsto_nhds_unique h1 h2
    have hglim' : Tendsto (fun a => Lplus - F a) atBot (nhds l₁) := by
      have hEq : (fun a => g a) = fun a => Lplus - F a := by
        funext a
        exact hg_eq a
      simpa [hEq] using hglim
    let Lminus : ℝ := Lplus - l₁
    have hbot : Tendsto F atBot (nhds Lminus) := by
      have hconst : Tendsto (fun _ : ℝ => Lplus) atBot (nhds Lplus) := tendsto_const_nhds
      have h := (hconst.sub hglim')
      have hfun : (fun a => Lplus - (Lplus - F a)) = fun a => F a := by
        funext a
        ring
      simpa [Lminus, hfun] using h
    have hh_eq : ∀ b, h b = F b - Lminus := by
      intro b
      have h1 : Tendsto (fun a : ℝ => ∫ x in a..b, f x) atBot (nhds (h b)) := hh b
      have h2 :
          Tendsto (fun a : ℝ => ∫ x in a..b, f x) atBot (nhds (F b - Lminus)) := by
        have h2' :=
          ImproperIntegral.tendsto_intervalIntegral_atBot_of_base (f := f) hInt (b := b) hbot
        simpa [F] using h2'
      exact tendsto_nhds_unique h1 h2
    have hhtend' : Tendsto (fun b => F b - Lminus) atTop (nhds l₂) := by
      have hEq : (fun b => h b) = fun b => F b - Lminus := by
        funext b
        exact hh_eq b
      simpa [hEq] using hhtend
    have hlimit : Tendsto (fun b => F b - Lminus) atTop (nhds (Lplus - Lminus)) :=
      hTop.sub tendsto_const_nhds
    have hl2 : l₂ = Lplus - Lminus := tendsto_nhds_unique hhtend' hlimit
    have hl1 : Lplus - Lminus = l₁ := by
      simp [Lminus]
    simpa [hl1] using hl2.symm
  · intro hR
    rcases hR with ⟨g, l, hg, hglim⟩
    let Lplus : ℝ := g 0
    have hTop : Tendsto F atTop (nhds Lplus) := by
      simpa [F, Lplus] using hg 0
    have hg_eq : ∀ a, g a = Lplus - F a := by
      intro a
      have h1 : Tendsto (fun b => F b - F a) atTop (nhds (g a)) := by
        simpa [hEqInt] using hg a
      have h2 : Tendsto (fun b => F b - F a) atTop (nhds (Lplus - F a)) :=
        hTop.sub tendsto_const_nhds
      exact tendsto_nhds_unique h1 h2
    have hglim' : Tendsto (fun a => Lplus - F a) atBot (nhds l) := by
      have hEq : (fun a => g a) = fun a => Lplus - F a := by
        funext a
        exact hg_eq a
      simpa [hEq] using hglim
    let Lminus : ℝ := Lplus - l
    have hbot : Tendsto F atBot (nhds Lminus) := by
      have hconst : Tendsto (fun _ : ℝ => Lplus) atBot (nhds Lplus) := tendsto_const_nhds
      have h := (hconst.sub hglim')
      have hfun : (fun a => Lplus - (Lplus - F a)) = fun a => F a := by
        funext a
        ring
      simpa [Lminus, hfun] using h
    have hProd :
        Tendsto (fun p : ℝ × ℝ => ∫ x in p.1..p.2, f x) (Filter.atBot ×ˢ Filter.atTop)
          (nhds (Lplus - Lminus)) :=
      ImproperIntegral.tendsto_intervalIntegral_atBot_atTop_of_base (f := f) hInt hbot hTop
    have hval : Lplus - Lminus = l := by
      simp [Lminus]
    have hImp : ImproperIntegral.RealLine f l := by
      refine ⟨hInt, ?_⟩
      simpa [hval] using hProd
    have hpair : Tendsto (fun a : ℝ => (-a, a)) atTop (Filter.atBot ×ˢ Filter.atTop) :=
      tendsto_neg_atTop_atBot.prodMk tendsto_id
    have hSymmTend :
        Tendsto (fun a : ℝ => ∫ x in (-a)..a, f x) atTop (nhds l) := by
      have hcomp := hProd.comp hpair
      simpa only [Function.comp_def, hval] using hcomp
    exact ⟨l, hImp, hSymmTend⟩

/-- For a nonnegative function integrable on every `[a, c]`, convergence of the
improper integral to `l` is equivalent to convergence to `l` of its partial
integrals along any sequence of upper endpoints tending to `+∞`. -/
theorem ImproperIntegral.atTop_iff_tendsto_seq {f : ℝ → ℝ} {a l : ℝ}
    (hInt : ∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (hpos : ∀ t, a ≤ t → 0 ≤ f t) {x : ℕ → ℝ}
    (hx : Tendsto x atTop atTop) :
    ImproperIntegral.AtTop f a l ↔
      Tendsto (fun n => ∫ t in a..x n, f t) atTop (nhds l) := by
  constructor
  · intro h
    exact h.2.comp hx
  · intro h
    let g : ℝ → ℝ := fun t => ∫ u in a..max t a, f u
    have hg : Monotone g := intervalIntegral.monotone_integral_max hInt hpos
    have heq : g =ᶠ[atTop] (fun t : ℝ => ∫ u in a..t, f u) := by
      filter_upwards [Ici_mem_atTop a] with t ht
      simp only [Set.mem_Ici] at ht
      simp [g, max_eq_left ht]
    have hsample : Tendsto (g ∘ x) atTop (nhds l) :=
      h.congr' (heq.comp_tendsto hx).symm
    have hlim : Tendsto g atTop (nhds l) :=
      (tendsto_iff_tendsto_subseq_of_monotone hg hx).2 hsample
    exact ⟨hInt, hlim.congr' heq⟩
