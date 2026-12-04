/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Mean value theorems on real intervals

This module proves Rolle's theorem and the ordinary and Cauchy mean value
theorems for functions continuous on a closed real interval and differentiable
on its interior. It uses the sign of the derivative to compare endpoint
values. A change from a nonpositive to a nonnegative derivative gives a
minimum, and the reversed sign pattern gives a maximum.
-/

open Set Filter
open scoped Topology

public section

/-- Rolle's theorem: a continuous function on a closed interval, differentiable
on its interior, and equal at endpoints has a zero derivative inside. -/
theorem rolle
    {f : ℝ → ℝ} {a b : ℝ} (h₁ : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hend : f a = f b) :
    ∃ c ∈ Set.Ioo a b, deriv f c = 0 := by
  classical
  have hle : a ≤ b := h₁.le
  have hcompact : IsCompact (Set.Icc a b) := isCompact_Icc
  have hnonempty : (Set.Icc a b).Nonempty := ⟨a, ⟨le_rfl, hle⟩⟩
  obtain ⟨cmin, hcmin, hmin⟩ :=
    hcompact.exists_isMinOn hnonempty hcont
  obtain ⟨cmax, hcmax, hmax⟩ :=
    hcompact.exists_isMaxOn hnonempty hcont
  have hmin_on : ∀ x ∈ Set.Icc a b, f cmin ≤ f x := by
    simpa [isMinOn_iff] using hmin
  have hmax_on : ∀ x ∈ Set.Icc a b, f x ≤ f cmax := by
    simpa [isMaxOn_iff] using hmax
  have hmax_ge : f a ≤ f cmax := hmax_on _ ⟨le_rfl, hle⟩
  have hmin_le : f cmin ≤ f a := hmin_on _ ⟨le_rfl, hle⟩
  by_cases hmax_gt : f cmax > f a
  · have hne_a : cmax ≠ a := by
      intro h
      have : f cmax = f a := by simp [h]
      linarith
    have hne_b : cmax ≠ b := by
      intro h
      have : f cmax = f b := by simp [h]
      have : f cmax = f a := by simpa [hend] using this
      linarith
    have hlt_a : a < cmax := lt_of_le_of_ne hcmax.1 hne_a.symm
    have hlt_b : cmax < b := lt_of_le_of_ne hcmax.2 hne_b
    have hcmaxIoo : cmax ∈ Set.Ioo a b := ⟨hlt_a, hlt_b⟩
    have hrelmax : IsLocalMaxOn f (Set.Ioo a b) cmax := by
      have hmem : {x | f x ≤ f cmax} ∈ 𝓝[Set.Ioo a b] cmax := by
        refine (Metric.mem_nhdsWithin_iff).2 ⟨1, by norm_num, ?_⟩
        intro x hx
        exact hmax_on x ⟨hx.2.1.le, hx.2.2.le⟩
      exact hmem
    have hdiff_cmax : DifferentiableAt ℝ f cmax :=
      hdiff.differentiableAt (isOpen_Ioo.mem_nhds hcmaxIoo)
    exact
      ⟨cmax, hcmaxIoo,
        (hrelmax.isLocalMax (isOpen_Ioo.mem_nhds hcmaxIoo)).hasDerivAt_eq_zero hdiff_cmax.hasDerivAt⟩
  · have hmax_eq : f cmax = f a := le_antisymm (le_of_not_gt hmax_gt) hmax_ge
    by_cases hmin_lt : f cmin < f a
    · have hne_a : cmin ≠ a := by
        intro h
        have : f cmin = f a := by simp [h]
        linarith
      have hne_b : cmin ≠ b := by
        intro h
        have : f cmin = f b := by simp [h]
        have : f cmin = f a := by simpa [hend] using this
        linarith
      have hlt_a : a < cmin := lt_of_le_of_ne hcmin.1 hne_a.symm
      have hlt_b : cmin < b := lt_of_le_of_ne hcmin.2 hne_b
      have hcminIoo : cmin ∈ Set.Ioo a b := ⟨hlt_a, hlt_b⟩
      have hrelmin : IsLocalMinOn f (Set.Ioo a b) cmin := by
        have hmem : {x | f cmin ≤ f x} ∈ 𝓝[Set.Ioo a b] cmin := by
          refine (Metric.mem_nhdsWithin_iff).2 ⟨1, by norm_num, ?_⟩
          intro x hx
          exact hmin_on x ⟨hx.2.1.le, hx.2.2.le⟩
        exact hmem
      have hdiff_cmin : DifferentiableAt ℝ f cmin :=
        hdiff.differentiableAt (isOpen_Ioo.mem_nhds hcminIoo)
      exact
        ⟨cmin, hcminIoo,
          (hrelmin.isLocalMin (isOpen_Ioo.mem_nhds hcminIoo)).hasDerivAt_eq_zero hdiff_cmin.hasDerivAt⟩
    · have hmin_eq : f cmin = f a :=
        le_antisymm hmin_le (le_of_not_gt hmin_lt)
      have hconst : ∀ x ∈ Set.Icc a b, f x = f a := by
        intro x hx
        have hx_ge : f a ≤ f x := by
          have hx_ge' : f cmin ≤ f x := hmin_on x hx
          simpa [hmin_eq] using hx_ge'
        have hx_le : f x ≤ f a := by
          have hx_le' : f x ≤ f cmax := hmax_on x hx
          simpa [hmax_eq] using hx_le'
        exact le_antisymm hx_le hx_ge
      have hconstIoo : ∀ x ∈ Set.Ioo a b, f x = f a := fun x hx =>
        hconst x ⟨hx.1.le, hx.2.le⟩
      have hcIoo_mid : (a + b) / 2 ∈ Set.Ioo a b := by
        constructor <;> linarith
      let c : ℝ := (a + b) / 2
      have hcIoo : c ∈ Set.Ioo a b := by
        simpa [c] using hcIoo_mid
      have hdiff_c : DifferentiableAt ℝ f c :=
        hdiff.differentiableAt (isOpen_Ioo.mem_nhds hcIoo)
      have hrelmax : IsLocalMaxOn f (Set.Ioo a b) c := by
        have hmem : {x | f x ≤ f c} ∈ 𝓝[Set.Ioo a b] c := by
          refine (Metric.mem_nhdsWithin_iff).2 ⟨1, by norm_num, ?_⟩
          intro x hx
          have hxconst : f x = f a := hconstIoo x hx.2
          have hcconst : f c = f a := hconstIoo c hcIoo
          simpa [hxconst, hcconst]
        exact hmem
      exact
        ⟨c, hcIoo, (hrelmax.isLocalMax (isOpen_Ioo.mem_nhds hcIoo)).hasDerivAt_eq_zero hdiff_c.hasDerivAt⟩

/-- If a real-valued function is continuous on a closed interval and differentiable
on its interior, an interior point realizes its secant slope as its derivative. -/
theorem mean_value_theorem
    {f : ℝ → ℝ} {a b : ℝ} (h₁ : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b, f b - f a = deriv f c * (b - a) := by
  classical
  have hne : b - a ≠ 0 := sub_ne_zero.mpr h₁.ne'
  let m : ℝ := (f b - f a) / (b - a)
  let g : ℝ → ℝ := (f - fun _ => f b) - (fun x => m * (x - b))
  have hmul : m * (b - a) = f b - f a := by
    change ((f b - f a) / (b - a)) * (b - a) = f b - f a
    field_simp [hne]
  have hga : g a = 0 := by
    calc
      g a = f a - f b - m * (a - b) := rfl
      _ = f a - f b + m * (b - a) := by ring
      _ = f a - f b + (f b - f a) := by simp [hmul]
      _ = 0 := by ring
  have hgb : g b = 0 := by
    simp [g]
  have hcont_const : ContinuousOn (fun _ => f b) (Set.Icc a b) :=
    continuous_const.continuousOn
  have hcont_linear : ContinuousOn (fun x => m * (x - b)) (Set.Icc a b) := by
    have hconst : Continuous fun _ : ℝ => m := continuous_const
    have hsub : Continuous fun x : ℝ => x - b :=
      continuous_id.sub continuous_const
    exact (hconst.mul hsub).continuousOn
  have hcont_g : ContinuousOn g (Set.Icc a b) :=
    (hcont.sub hcont_const).sub hcont_linear
  have hdiff_const : DifferentiableOn ℝ (fun _ : ℝ => f b) (Set.Ioo a b) :=
    differentiableOn_const (c := f b) (s := Set.Ioo a b)
  have hdiff_linear : DifferentiableOn ℝ (fun x => m * (x - b)) (Set.Ioo a b) := by
    have hsub : Differentiable ℝ fun x : ℝ => x - b :=
      differentiable_id.sub_const b
    exact (hsub.const_mul m).differentiableOn
  have hdiff_g : DifferentiableOn ℝ g (Set.Ioo a b) :=
    (hdiff.sub hdiff_const).sub hdiff_linear
  obtain ⟨c, hc, hderivg⟩ :=
    rolle h₁ hcont_g hdiff_g (by simp [hga, hgb])
  have hderiv_f : DifferentiableAt ℝ f c :=
    hdiff.differentiableAt (isOpen_Ioo.mem_nhds hc)
  have hderiv_const_at : HasDerivAt (fun _ : ℝ => f b) 0 c := by
    simpa using (hasDerivAt_const c (f b))
  have hderiv_sub : HasDerivAt (fun x : ℝ => x - b) 1 c := by
    simpa using (hasDerivAt_id c).sub_const b
  have hderiv_linear_at : HasDerivAt (fun x : ℝ => m * (x - b)) m c := by
    simpa using (hderiv_sub.const_mul m)
  have hderivg' : deriv g c = deriv f c - m := by
    have h :=
      ((hderiv_f.hasDerivAt.sub hderiv_const_at).sub hderiv_linear_at).deriv
    change deriv ((f - fun _ => f b) - (fun x => m * (x - b))) c = _
    simpa [g] using h
  have hfm : deriv f c = m := by
    have hzero : deriv f c - m = 0 := by
      simpa [hderivg'] using hderivg
    exact sub_eq_zero.mp hzero
  refine ⟨c, hc, ?_⟩
  calc
    f b - f a = m * (b - a) := by simp [hmul]
    _ = deriv f c * (b - a) := by simp [hfm]

/-- For two functions continuous on a closed interval and differentiable on its
interior, an interior point satisfies Cauchy's mean-value identity. -/
theorem cauchy_mean_value_theorem
    {f φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont_f : ContinuousOn f (Set.Icc a b))
    (hcont_φ : ContinuousOn φ (Set.Icc a b))
    (hdiff_f : DifferentiableOn ℝ f (Set.Ioo a b))
    (hdiff_φ : DifferentiableOn ℝ φ (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b,
      (f b - f a) * deriv φ c = deriv f c * (φ b - φ a) := by
  classical
  -- Auxiliary function for Rolle in Cauchy's MVT.
  let g : ℝ → ℝ := fun x => (f b - f a) * φ x - (φ b - φ a) * f x
  -- Helper: g has equal endpoint values.
  have hga : g a = g b := by
    dsimp [g]
    ring
  -- Helper: g is continuous on the closed interval.
  have hcont_g : ContinuousOn g (Set.Icc a b) := by
    have hcont1 :
        ContinuousOn (fun x => (f b - f a) * φ x) (Set.Icc a b) :=
      continuousOn_const.mul hcont_φ
    have hcont2 :
        ContinuousOn (fun x => (φ b - φ a) * f x) (Set.Icc a b) :=
      continuousOn_const.mul hcont_f
    change ContinuousOn ((fun x => (f b - f a) * φ x) - (fun x => (φ b - φ a) * f x)) (Set.Icc a b)
    exact hcont1.sub hcont2
  -- Helper: g is differentiable on the open interval.
  have hdiff_g : DifferentiableOn ℝ g (Set.Ioo a b) := by
    have hdiff1 :
        DifferentiableOn ℝ (fun x => (f b - f a) * φ x) (Set.Ioo a b) :=
      hdiff_φ.const_mul (f b - f a)
    have hdiff2 :
        DifferentiableOn ℝ (fun x => (φ b - φ a) * f x) (Set.Ioo a b) :=
      hdiff_f.const_mul (φ b - φ a)
    change DifferentiableOn ℝ ((fun x => (f b - f a) * φ x) - (fun x => (φ b - φ a) * f x)) (Set.Ioo a b)
    exact hdiff1.sub hdiff2
  obtain ⟨c, hc, hderivg⟩ := rolle hab hcont_g hdiff_g hga
  have hderiv_f : DifferentiableAt ℝ f c :=
    hdiff_f.differentiableAt (isOpen_Ioo.mem_nhds hc)
  have hderiv_φ : DifferentiableAt ℝ φ c :=
    hdiff_φ.differentiableAt (isOpen_Ioo.mem_nhds hc)
  -- Helper: derivative of g at c.
  have hderivg' :
      deriv g c =
        (f b - f a) * deriv φ c - (φ b - φ a) * deriv f c := by
    have h1 :
        HasDerivAt (fun x => (f b - f a) * φ x)
          ((f b - f a) * deriv φ c) c := by
      simpa using (hderiv_φ.hasDerivAt.const_mul (f b - f a))
    have h2 :
        HasDerivAt (fun x => (φ b - φ a) * f x)
          ((φ b - φ a) * deriv f c) c := by
      simpa using (hderiv_f.hasDerivAt.const_mul (φ b - φ a))
    have h := (h1.sub h2).deriv
    change deriv ((fun x => (f b - f a) * φ x) - (fun x => (φ b - φ a) * f x)) c = _
    simpa [Pi.sub_apply] using h
  have hzero :
      (f b - f a) * deriv φ c - (φ b - φ a) * deriv f c = 0 := by
    simpa [hderivg'] using hderivg
  have hmain :
      (f b - f a) * deriv φ c = (φ b - φ a) * deriv f c :=
    sub_eq_zero.mp hzero
  refine ⟨c, hc, ?_⟩
  simpa [mul_comm] using hmain

/-- A nonpositive derivative on an interval forces the endpoint value to be no larger. -/
lemma mvt_le_of_deriv_nonpos {f : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hcont : ContinuousOn f (Set.Icc x y))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo x y))
    (hderiv : ∀ z ∈ Set.Ioo x y, deriv f z ≤ 0) :
    f y ≤ f x := by
  have hsub : f y - f x ≤ 0 := by
    obtain ⟨c, hc, hsec⟩ := mean_value_theorem hxy hcont hdiff
    have hmul : deriv f c * (y - x) ≤ 0 := by
      have hdc : deriv f c ≤ 0 := hderiv c hc
      have hpos : 0 ≤ y - x := sub_nonneg.mpr hxy.le
      exact mul_nonpos_of_nonpos_of_nonneg hdc hpos
    simpa [hsec] using hmul
  exact sub_nonpos.mp hsub

/-- A nonnegative derivative on an interval forces the left endpoint value to be no larger. -/
lemma mvt_ge_of_deriv_nonneg {f : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hcont : ContinuousOn f (Set.Icc x y))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo x y))
    (hderiv : ∀ z ∈ Set.Ioo x y, 0 ≤ deriv f z) :
    f x ≤ f y := by
  have hsub : 0 ≤ f y - f x := by
    obtain ⟨c, hc, hsec⟩ := mean_value_theorem hxy hcont hdiff
    have hmul : 0 ≤ deriv f c * (y - x) := by
      have hdc : 0 ≤ deriv f c := hderiv c hc
      have hpos : 0 ≤ y - x := sub_nonneg.mpr hxy.le
      exact mul_nonneg hdc hpos
    simpa [hsec] using hmul
  exact sub_nonneg.mp hsub

/-- If the derivative is nonpositive to the left of an interior point and
nonnegative to its right, that point minimizes the function on the interval. -/
theorem absMinOf_deriv_nonpos_left_nonneg_right
    {f : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Set.Ioo a b)
    (hcont : ContinuousOn f (Set.Ioo a b))
    (hdiff₁ : DifferentiableOn ℝ f (Set.Ioo a c))
    (hdiff₂ : DifferentiableOn ℝ f (Set.Ioo c b))
    (hle : ∀ x ∈ Set.Ioo a c, deriv f x ≤ 0)
    (hge : ∀ x ∈ Set.Ioo c b, 0 ≤ deriv f x) :
    IsMinOn f (Set.Ioo a b) c := by
  intro x hx
  rcases lt_trichotomy x c with hxc | rfl | hcx
  · -- case `x < c`
    have hsubset : Set.Icc x c ⊆ Set.Ioo a b := by
      intro t ht
      exact ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hc.2⟩
    have hcont' : ContinuousOn f (Set.Icc x c) := hcont.mono hsubset
    have hsubset_diff : Set.Ioo x c ⊆ Set.Ioo a c := by
      intro z hz
      exact ⟨lt_trans hx.1 hz.1, hz.2⟩
    have hdiff' : DifferentiableOn ℝ f (Set.Ioo x c) :=
      hdiff₁.mono hsubset_diff
    have hderiv' : ∀ z ∈ Set.Ioo x c, deriv f z ≤ 0 := by
      intro z hz
      exact hle z ⟨lt_trans hx.1 hz.1, hz.2⟩
    exact mvt_le_of_deriv_nonpos hxc hcont' hdiff' hderiv'
  · -- case `x = c`
    simp
  · -- case `c < x`
    have hsubset : Set.Icc c x ⊆ Set.Ioo a b := by
      intro t ht
      exact ⟨lt_of_lt_of_le hc.1 ht.1, lt_of_le_of_lt ht.2 hx.2⟩
    have hcont' : ContinuousOn f (Set.Icc c x) := hcont.mono hsubset
    have hsubset_diff : Set.Ioo c x ⊆ Set.Ioo c b := by
      intro z hz
      exact ⟨hz.1, lt_trans hz.2 hx.2⟩
    have hdiff' : DifferentiableOn ℝ f (Set.Ioo c x) :=
      hdiff₂.mono hsubset_diff
    have hderiv' : ∀ z ∈ Set.Ioo c x, 0 ≤ deriv f z := by
      intro z hz
      exact hge z ⟨hz.1, lt_trans hz.2 hx.2⟩
    exact mvt_ge_of_deriv_nonneg hcx hcont' hdiff' hderiv'

/-- Opposite derivative signs on either side of a point give an absolute maximum there. -/
theorem absMaxOf_deriv_nonneg_left_nonpos_right
    {f : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Set.Ioo a b)
    (hcont : ContinuousOn f (Set.Ioo a b))
    (hdiff₁ : DifferentiableOn ℝ f (Set.Ioo a c))
    (hdiff₂ : DifferentiableOn ℝ f (Set.Ioo c b))
    (hge : ∀ x ∈ Set.Ioo a c, 0 ≤ deriv f x)
    (hle : ∀ x ∈ Set.Ioo c b, deriv f x ≤ 0) :
    IsMaxOn f (Set.Ioo a b) c := by
  intro x hx
  rcases lt_trichotomy x c with hxc | rfl | hcx
  · -- case `x < c`
    have hsubset : Set.Icc x c ⊆ Set.Ioo a b := by
      intro t ht
      exact ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hc.2⟩
    have hcont' : ContinuousOn f (Set.Icc x c) := hcont.mono hsubset
    have hsubset_diff : Set.Ioo x c ⊆ Set.Ioo a c := by
      intro z hz
      exact ⟨lt_trans hx.1 hz.1, hz.2⟩
    have hdiff' : DifferentiableOn ℝ f (Set.Ioo x c) :=
      hdiff₁.mono hsubset_diff
    have hderiv' : ∀ z ∈ Set.Ioo x c, 0 ≤ deriv f z := by
      intro z hz
      exact hge z ⟨lt_trans hx.1 hz.1, hz.2⟩
    exact mvt_ge_of_deriv_nonneg hxc hcont' hdiff' hderiv'
  · -- case `x = c`
    simp
  · -- case `c < x`
    have hsubset : Set.Icc c x ⊆ Set.Ioo a b := by
      intro t ht
      exact ⟨lt_of_lt_of_le hc.1 ht.1, lt_of_le_of_lt ht.2 hx.2⟩
    have hcont' : ContinuousOn f (Set.Icc c x) := hcont.mono hsubset
    have hsubset_diff : Set.Ioo c x ⊆ Set.Ioo c b := by
      intro z hz
      exact ⟨hz.1, lt_trans hz.2 hx.2⟩
    have hdiff' : DifferentiableOn ℝ f (Set.Ioo c x) :=
      hdiff₂.mono hsubset_diff
    have hderiv' : ∀ z ∈ Set.Ioo c x, deriv f z ≤ 0 := by
      intro z hz
      exact hle z ⟨hz.1, lt_trans hz.2 hx.2⟩
    exact mvt_le_of_deriv_nonpos hcx hcont' hdiff' hderiv'

