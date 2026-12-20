/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Compact support of real functions

A real function has compact topological support exactly when it
vanishes outside some ordered closed interval. For continuous
functions with this property, continuity forces the values at the
endpoints to vanish as well. The interval integral is independent of
the chosen ordered closed interval containing the support.

The module relates the interval-based predicates to Mathlib's
`HasCompactSupport` and gives symmetric interval bounds on topological
support.

## References

* Terence Tao, *Analysis II*, Chapter 3, Section 3.8.
-/

public section

/-- A function `f : ℝ → ℝ` is supported on `[a,b]` if `a ≤ b` and `f(x) = 0` for all
`x ∈ ℝ \ [a,b]`. -/
def IsSupportedOnIcc (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  a ≤ b ∧ ∀ x : ℝ, x ∉ Set.Icc a b → f x = 0

/-- Interval support is equivalent to ordered endpoints and containment of the function support. -/
theorem isSupportedOnIcc_iff_support_subset (a b : ℝ) (f : ℝ → ℝ) :
    IsSupportedOnIcc a b f ↔ a ≤ b ∧ Function.support f ⊆ Set.Icc a b := by
  simp only [IsSupportedOnIcc, Function.support_subset_iff']

/-- The support of a compactly supported real function is contained in an ordered closed interval. -/
theorem HasCompactSupport.exists_support_subset_Icc {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∃ a b : ℝ, a ≤ b ∧ Function.support f ⊆ Set.Icc a b := by
  rcases hf.bddBelow with ⟨a, ha⟩
  rcases hf.bddAbove with ⟨b, hb⟩
  refine ⟨min a b, b, min_le_right _ _, ?_⟩
  intro x hx
  exact ⟨(min_le_left _ _).trans (ha (subset_closure hx)), hb (subset_closure hx)⟩

/-- A real function has compact support exactly when it vanishes outside some ordered closed interval. -/
theorem hasCompactSupport_iff_exists_isSupportedOnIcc (f : ℝ → ℝ) :
    HasCompactSupport f ↔ ∃ a b : ℝ, IsSupportedOnIcc a b f := by
  constructor
  · intro hf
    rcases hf.exists_support_subset_Icc with ⟨a, b, hab, hs⟩
    exact ⟨a, b, (isSupportedOnIcc_iff_support_subset a b f).2 ⟨hab, hs⟩⟩
  · rintro ⟨a, b, hab⟩
    exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((isSupportedOnIcc_iff_support_subset a b f).1 hab).2

/-- A continuous function supported on a closed interval vanishes at its left endpoint. -/
lemma IsSupportedOnIcc.eq_zero_left
    {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : IsSupportedOnIcc a b f) :
    f a = 0 := by
  rcases hab with ⟨_, hsupp⟩
  have hcont : ContinuousWithinAt f (Set.Iio a) a := hf.continuousWithinAt
  have hmem : a ∈ closure (Set.Iio a) := by
    simp [closure_Iio]
  have hzero_on : ∀ y ∈ Set.Iio a, f y = 0 := by
    intro y hy
    have hy_not_Icc : y ∉ Set.Icc a b := by
      intro hyIcc
      exact (not_lt_of_ge hyIcc.1) hy
    exact hsupp y hy_not_Icc
  exact ContinuousWithinAt.eq_const_of_mem_closure hcont hmem hzero_on

/-- A continuous function supported on a closed interval vanishes at its right endpoint. -/
lemma IsSupportedOnIcc.eq_zero_right
    {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : IsSupportedOnIcc a b f) :
    f b = 0 := by
  rcases hab with ⟨_, hsupp⟩
  have hcont : ContinuousWithinAt f (Set.Ioi b) b := hf.continuousWithinAt
  have hmem : b ∈ closure (Set.Ioi b) := by
    simp [closure_Ioi]
  have hzero_on : ∀ y ∈ Set.Ioi b, f y = 0 := by
    intro y hy
    have hy_not_Icc : y ∉ Set.Icc a b := by
      intro hyIcc
      exact (not_lt_of_ge hyIcc.2) hy
    exact hsupp y hy_not_Icc
  exact ContinuousWithinAt.eq_const_of_mem_closure hcont hmem hzero_on

/-- The support of a continuous function supported on a closed interval lies in the corresponding left-open interval. -/
lemma IsSupportedOnIcc.support_subset_Ioc
    {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : IsSupportedOnIcc a b f) :
    Function.support f ⊆ Set.Ioc a b := by
  have hsupp : ∀ x : ℝ, x ∉ Set.Icc a b → f x = 0 := hab.2
  rw [Function.support_subset_iff']
  intro x hx_not_Ioc
  by_cases hx_eq_a : x = a
  · rw [hx_eq_a]
    exact IsSupportedOnIcc.eq_zero_left hf hab
  · rcases lt_or_gt_of_ne hx_eq_a with hx_lt_a | ha_lt_x
    · have hx_not_Icc : x ∉ Set.Icc a b := by
        intro hxIcc
        exact (not_lt_of_ge hxIcc.1) hx_lt_a
      exact hsupp x hx_not_Icc
    · have hx_not_le_b : ¬ x ≤ b := by
        intro hx_le_b
        have hx_mem_Ioc : x ∈ Set.Ioc a b := by
          exact ⟨ha_lt_x, hx_le_b⟩
        exact hx_not_Ioc hx_mem_Ioc
      have hb_lt_x : b < x := lt_of_not_ge hx_not_le_b
      have hx_not_Icc : x ∉ Set.Icc a b := by
        intro hxIcc
        exact (not_lt_of_ge hxIcc.2) hb_lt_x
      exact hsupp x hx_not_Icc

/-- The interval integrals of a continuous function over two supporting intervals agree. -/
lemma integral_eq_of_supported_on_two_Icc
    (f : ℝ → ℝ) (hf : Continuous f) (a b c d : ℝ)
    (hab : IsSupportedOnIcc a b f) (hcd : IsSupportedOnIcc c d f) :
    ∫ x in a..b, f x = ∫ x in c..d, f x := by
  have hsupp_ab : Function.support f ⊆ Set.Ioc a b :=
    IsSupportedOnIcc.support_subset_Ioc hf hab
  have hsupp_cd : Function.support f ⊆ Set.Ioc c d :=
    IsSupportedOnIcc.support_subset_Ioc hf hcd
  have hab_eq_global : (∫ x in a..b, f x) = ∫ x, f x :=
    intervalIntegral.integral_eq_integral_of_support_subset hsupp_ab
  have hcd_eq_global : (∫ x in c..d, f x) = ∫ x, f x :=
    intervalIntegral.integral_eq_integral_of_support_subset hsupp_cd
  calc
    ∫ x in a..b, f x = ∫ x, f x := hab_eq_global
    _ = ∫ x in c..d, f x := hcd_eq_global.symm


/-- The topological support of a compactly supported real function is contained in a
symmetric open interval of positive radius. -/
lemma HasCompactSupport.exists_tsupport_subset_Ioo {g : ℝ → ℝ} (hg : HasCompactSupport g) :
    ∃ R > 0, tsupport g ⊆ Set.Ioo (-R) R := by
  -- Compact support is bounded, so it sits inside some open ball around the origin.
  obtain ⟨R, hR, hsub⟩ := hg.isCompact.isBounded.subset_ball_lt (0 : ℝ) 0
  refine ⟨R, hR, ?_⟩
  simpa [Real.ball_eq_Ioo] using hsub

open scoped CompactlySupported in
/-- The topological support of a compactly supported continuous real function is contained in a
symmetric closed interval of positive radius. -/
lemma CompactlySupportedContinuousMap.exists_tsupport_subset_Icc (f : C_c(ℝ, ℝ)) :
    ∃ R > 0, tsupport f ⊆ Set.Icc (-R) R := by
  obtain ⟨R, hR, hsub⟩ := f.hasCompactSupport.exists_tsupport_subset_Ioo
  exact ⟨R, hR, hsub.trans Set.Ioo_subset_Icc_self⟩

/-- A real function is compactly supported when it vanishes outside some ordered closed interval. -/
@[expose] def IsCompactlySupported (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, IsSupportedOnIcc a b f

/-- The oriented Lebesgue interval integral of `f` from `a` to `b`. -/
@[expose] noncomputable def compactSupportIntegral (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, f x

/-- A compactly supported real function has its support in an ordered closed interval. -/
lemma IsCompactlySupported.exists_support_subset_Icc
    (u : ℝ → ℝ) (hu : IsCompactlySupported u) :
    ∃ a b : ℝ, a ≤ b ∧ Function.support u ⊆ Set.Icc a b := by
  rcases hu with ⟨a, b, hab⟩
  exact ⟨a, b, (isSupportedOnIcc_iff_support_subset a b u).1 hab⟩

/-- Interval compact support implies compactness of the topological support. -/
lemma IsCompactlySupported.hasCompactSupport
    (u : ℝ → ℝ) (hu : IsCompactlySupported u) : HasCompactSupport u :=
  (hasCompactSupport_iff_exists_isSupportedOnIcc u).2 hu

/-- A real function vanishes outside an ordered closed interval exactly when it has compact support. -/
theorem isCompactlySupported_iff_hasCompactSupport (f : ℝ → ℝ) :
    IsCompactlySupported f ↔ HasCompactSupport f :=
  (hasCompactSupport_iff_exists_isSupportedOnIcc f).symm
