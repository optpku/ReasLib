/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Real
public import ReasLib.Topology.Compactness.FiberCover

/-!
# Real-valued functions on compact spaces

A continuous real-valued function on a compact space is bounded in absolute value
and attains its minimum and maximum if the space is nonempty. The extrema also
exist for a function continuous on a nonempty compact subset.

If open sets cover the zero fiber of a continuous real-valued function inside a
compact set, finitely many of them cover all points of that compact set where the
absolute value of the function is sufficiently small.

## References

* Jiri Lebl, *Introduction to Real Analysis, Volume I*, Chapter 7, Section 7.5.
-/

namespace Continuous

/-- A continuous real-valued function on a compact space is bounded in absolute value
and, if the space is nonempty, attains both a maximum and a minimum. -/
public theorem bounded_and_exists_extrema {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℝ} (hf : Continuous f) :
    (∃ M : ℝ, ∀ x : X, |f x| ≤ M) ∧
      (Nonempty X → ∃ x_max x_min : X, (∀ x : X, f x ≤ f x_max) ∧
        (∀ x : X, f x_min ≤ f x)) := by
  have hcompact : IsCompact (Set.univ : Set X) := isCompact_univ
  have hcont : ContinuousOn f (Set.univ : Set X) := hf.continuousOn
  constructor
  · rcases hcompact.exists_bound_of_continuousOn hcont with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro x
    simpa [Real.norm_eq_abs] using hC x (Set.mem_univ x)
  · intro hne
    have hne_univ : (Set.univ : Set X).Nonempty := by
      rcases hne with ⟨x⟩
      exact ⟨x, Set.mem_univ x⟩
    rcases hcompact.exists_isMaxOn hne_univ hcont with ⟨x_max, _, hx_max⟩
    rcases hcompact.exists_isMinOn hne_univ hcont with ⟨x_min, _, hx_min⟩
    refine ⟨x_max, x_min, ?_, ?_⟩
    · simpa [isMaxOn_univ_iff] using hx_max
    · simpa [isMinOn_univ_iff] using hx_min

/-- A continuous real-valued function on a nonempty compact pseudo-metric space attains
both a minimum and a maximum. -/
public theorem exists_min_max {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X → ℝ} (hf : Continuous f) :
    ∃ x_min x_max : X, ∀ x : X, f x_min ≤ f x ∧ f x ≤ f x_max := by
  classical
  have hcompact :
      IsCompact (f '' (Set.univ : Set X)) :=
    isCompact_univ.image hf
  have hnonempty : (f '' (Set.univ : Set X)).Nonempty := by
    obtain ⟨x0⟩ := (inferInstance : Nonempty X)
    exact ⟨f x0, ⟨x0, trivial, rfl⟩⟩
  obtain ⟨ymax, hymax⟩ := hcompact.exists_isGreatest hnonempty
  obtain ⟨ymin, hymin⟩ := hcompact.exists_isLeast hnonempty
  rcases hymax.1 with ⟨x_max, -, rfl⟩
  rcases hymin.1 with ⟨x_min, -, rfl⟩
  refine ⟨x_min, x_max, ?_⟩
  intro x
  have hx : f x ∈ f '' (Set.univ : Set X) := ⟨x, trivial, rfl⟩
  constructor
  · exact hymin.2 hx
  · exact hymax.2 hx

end Continuous

/-- A continuous real-valued function on a nonempty compact set attains both a minimum
and a maximum on that set. -/
public theorem IsCompact.exists_min_max_on {X : Type*} [TopologicalSpace X]
    {s : Set X} {f : X → ℝ} (hs : IsCompact s) (hne : s.Nonempty)
    (hf : ContinuousOn f s) :
    (∃ c ∈ s, ∀ x ∈ s, f c ≤ f x) ∧
      (∃ d ∈ s, ∀ x ∈ s, f x ≤ f d) := by
  obtain ⟨c, hc, hmin⟩ := hs.exists_isMinOn hne hf
  obtain ⟨d, hd, hmax⟩ := hs.exists_isMaxOn hne hf
  exact ⟨⟨c, hc, isMinOn_iff.mp hmin⟩, ⟨d, hd, isMaxOn_iff.mp hmax⟩⟩

namespace IsCompact

/-- An open cover of the zero fiber in a compact
enclosure gives a finite cover of all levels sufficiently close to zero. -/
public lemma exists_small_level_cover {X ι : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {level : X → ℝ} (hLevel : Continuous level)
    {U : ι → Set X} (hOpen : ∀ i, IsOpen (U i))
    (hZero : ∀ x ∈ K, level x = 0 → ∃ i, x ∈ U i) :
    ∃ (charts : Finset ι) (ε : ℝ), 0 < ε ∧
      ∀ x ∈ K, |level x| < ε → ∃ i ∈ charts, x ∈ U i := by
  -- A metric ball inside the open neighborhood supplies the uniform cutoff.
  obtain ⟨charts, V, hV, hZeroV, hCover⟩ :=
    IsCompact.exists_finset_cover_near_fiber hK hLevel.continuousOn hOpen hZero
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hZeroV)
  refine ⟨charts, ε, hε, fun x hx hSmall ↦ hCover x hx (hBall ?_)⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hSmall

end IsCompact
