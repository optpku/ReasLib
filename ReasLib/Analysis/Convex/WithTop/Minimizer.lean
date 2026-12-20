/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.WithTopFunction
public import ReasLib.Analysis.Convex.Subdifferential.Inequality
public import ReasLib.Order.Minimizer
import Mathlib.Analysis.Convex.Extrema

/-!
# Minima of functions with values in `WithTop ℝ`

The infimum is taken in the extended reals so that unboundedness below can
be expressed. A global minimizer attains this infimum, and the union of the
real sublevels is the effective domain. A nonzero recession direction is
one along which forward steps never increase the objective from any point
of the effective domain.

Epigraph convexity gives convex sublevels and a convex set of minimizers,
and lower semicontinuity gives a closed minimizer set. A finite local
minimum of an epigraph-convex function is global. The zero-slope support
inequality also characterizes global minima.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 27.
-/

@[expose] public section

namespace WithTopConvexAnalysis

/-- The infimum in the completed range; it can equal negative infinity. -/
noncomputable def infimum {X : Type*} (f : X → WithTop ℝ) : EReal :=
  sInf (Set.range (withTopToEReal ∘ f))

/-- The future values along a nonzero recession direction never exceed the initial
value at any point of the effective domain. -/
def IsRecessionDirection {X : Type*} [AddCommGroup X] [Module ℝ X]
    (f : X → WithTop ℝ) (y : X) : Prop :=
  y ≠ 0 ∧ ∀ x ∈ withTopEffectiveDomain f, ∀ t : ℝ, 0 ≤ t → f (x + t • y) ≤ f x

/-- A global minimizer takes the infimum value in the completed range. -/
theorem mem_minimizers_iff_eq_infimum {X : Type*} {f : X → WithTop ℝ} {x : X} :
    x ∈ unconstrained_problem_solutions f ↔ withTopToEReal (f x) = infimum f := by
  rw [mem_unconstrained_problem_solutions_iff_forall_le]
  have hle (y : X) : infimum f ≤ withTopToEReal (f y) :=
    sInf_le (Set.mem_range_self y)
  constructor
  · intro hx
    exact le_antisymm (le_sInf (by rintro _ ⟨z, rfl⟩; exact WithBot.coe_le_coe.mpr (hx z))) (hle x)
  · intro hx y
    exact WithBot.coe_le_coe.mp (hx.trans_le (hle y))

/-- Every finite value belongs to some real sublevel. -/
theorem iUnion_sublevel_eq_domain {X : Type*} (f : X → WithTop ℝ) :
    (⋃ t : ℝ, {x | f x ≤ (t : WithTop ℝ)}) = withTopEffectiveDomain f := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨t, ht⟩
    exact lt_of_le_of_lt ht (WithTop.coe_lt_top t)
  · intro hx
    have hne : f x ≠ ⊤ := lt_top_iff_ne_top.mp hx
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
    exact ⟨t, ht.ge⟩

/-- Real-height sublevel sets of an epigraph-convex function are convex. -/
theorem IsConvex.convex_sublevel {X : Type*} [AddCommGroup X] [Module ℝ X]
    {f : X → WithTop ℝ} (hf : IsConvex f) (t : ℝ) :
    Convex ℝ {x | f x ≤ (t : WithTop ℝ)} := by
  have h := ((isConvex_iff_convexOn f).1 hf).convex_constrainedSublevelSet t
  have heq : constrainedSublevelSet (withTopEffectiveDomain f) f t = {x | f x ≤ (t : WithTop ℝ)} := by
    ext x
    exact ⟨And.right, fun hx => ⟨lt_of_le_of_lt hx (WithTop.coe_lt_top t), hx⟩⟩
  rwa [heq] at h

/-- All global minimizers of an epigraph-convex function form a convex set. -/
theorem IsConvex.convex_minimizers {X : Type*} [AddCommGroup X] [Module ℝ X]
    {f : X → WithTop ℝ} (hf : IsConvex f) : Convex ℝ (unconstrained_problem_solutions f) := by
  intro x hx y hy a b ha hb hab
  rw [mem_unconstrained_problem_solutions_iff_forall_le] at hx hy ⊢
  intro z
  cases heq : f z with
  | top => exact le_top
  | coe r =>
    exact hf.convex_sublevel r (heq ▸ hx z) (heq ▸ hy z) ha hb hab

/-- The global minimizers of a lower semicontinuous function form a closed set. -/
theorem isClosed_minimizers {X : Type*} [TopologicalSpace X] {f : X → WithTop ℝ}
    (hf : LowerSemicontinuous f) : IsClosed (unconstrained_problem_solutions f) := by
  have h : unconstrained_problem_solutions f = ⋂ y, f ⁻¹' Set.Iic (f y) := by
    ext x
    simp only [mem_unconstrained_problem_solutions_iff_forall_le, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Iic]
  rw [h]
  exact isClosed_iInter fun y => hf.isClosed_preimage (f y)

/-- For a lifted objective, the zero-slope inequality characterizes global minimizers. -/
theorem mem_minimizers_iff_zero_mem_inequalitySet {X : Type*} [AddCommGroup X] [Module ℝ X]
    {f : X → WithTop ℝ} (x : X) :
    x ∈ unconstrained_problem_solutions f ↔
      (0 : Module.Dual ℝ X) ∈ subgradientInequalitySet (withTopToEReal ∘ f) x := by
  simp [mem_unconstrained_problem_solutions_iff_forall_le, subgradientInequalitySet,
    SatisfiesSubgradientInequality, withTopToEReal]
  exact forall_congr' fun _ => WithBot.coe_le_coe.symm

/-- A finite local minimum of an epigraph-convex function is a global minimum. -/
theorem IsConvex.isMinOn_univ_of_isLocalMin {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → WithTop ℝ} (hf : IsConvex f) {x : X} (hx : x ∈ withTopEffectiveDomain f)
    (hloc : IsLocalMin f x) : IsMinOn f Set.univ x := by
  have hreal : IsLocalMinOn (withTopRealPart f) (withTopEffectiveDomain f) x := by
    filter_upwards [self_mem_nhdsWithin, hloc.isLocalMinOn (withTopEffectiveDomain f)] with z hz hzle
    have h := (withTopRealPart_le_iff hx).2
      (show f x ≤ ((withTopRealPart f z : ℝ) : WithTop ℝ) by rwa [coe_withTopRealPart hz])
    exact h
  have hg := IsMinOn.of_isLocalMinOn_of_convexOn hx hreal ((isConvex_iff_convexOn f).1 hf)
  rw [isMinOn_univ_iff]
  intro z
  by_cases hz : z ∈ withTopEffectiveDomain f
  · have h := (withTopRealPart_le_iff hx).1 (hg hz)
    rwa [coe_withTopRealPart hz] at h
  · have ht : f z = ⊤ := not_lt_top_iff.mp hz
    simp [ht]

end WithTopConvexAnalysis
