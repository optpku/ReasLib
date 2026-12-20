/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Epigraphs on the finite-value domain

The effective epigraph of an extended-real-valued function consists of pairs
with a finite function value and a real height at least that value. On the
finite-value domain, comparison with a real height agrees with comparison
in the extended reals. This also identifies the finite sublevel sets with
those of the real part on that domain.

The effective epigraph is closed when the finite-value domain is closed
and the real part is lower semicontinuous there. Continuity gives a
sufficient condition as well.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic
  Course* (2004), Chapter 3.
-/

@[expose] public section

universe u

/-- The effective epigraph of an extended-real-valued function, realized canonically as the real
epigraph of its finite real part over the domain where its values avoid both infinities. -/
abbrev effectiveEpigraph {X : Type u} (f : X → EReal) : Set (X × ℝ) :=
  {p | (f p.1 ≠ ⊤ ∧ f p.1 ≠ ⊥) ∧ extendedRealRealPart f p.1 ≤ p.2}

/-- On the finite-value domain, coercing the finite real part back to `EReal` recovers the
original extended-real value. -/
@[simp] theorem coe_extendedRealRealPart {X : Type u} {f : X → EReal} {x : X}
    (hx : f x ≠ ⊤ ∧ f x ≠ ⊥) :
    ((extendedRealRealPart f x : ℝ) : EReal) = f x := by
  rcases hx with ⟨hx_top, hx_bot⟩
  change ((f x).toReal : EReal) = f x
  exact EReal.coe_toReal hx_top hx_bot

/-- On the finite-value domain, a real upper bound on `extendedRealRealPart f x` is exactly an
upper bound on `f x` by the corresponding real point of `EReal`. -/
theorem extendedRealRealPart_le_iff {X : Type u} {f : X → EReal} {x : X}
    (hx : f x ≠ ⊤ ∧ f x ≠ ⊥) {r : ℝ} :
    extendedRealRealPart f x ≤ r ↔ f x ≤ (r : EReal) := by
  simpa only [coe_extendedRealRealPart hx] using
    (EReal.coe_le_coe_iff (x := extendedRealRealPart f x) (y := r)).symm

/-- On the finite-value domain, a real lower bound by `extendedRealRealPart f x` is exactly a
lower bound by the corresponding real point of `EReal`. -/
theorem le_extendedRealRealPart_iff {X : Type u} {f : X → EReal} {x : X}
    (hx : f x ≠ ⊤ ∧ f x ≠ ⊥) {r : ℝ} :
    r ≤ extendedRealRealPart f x ↔ (r : EReal) ≤ f x := by
  simpa only [coe_extendedRealRealPart hx] using
    (EReal.coe_le_coe_iff (x := r) (y := extendedRealRealPart f x)).symm

/-- At a real threshold, the sublevel set of an extended-real-valued function on its
finite-value domain equals the sublevel set of its real part on the same domain. -/
theorem finiteSublevelSet_eq_realPart {X : Type u} (f : X → EReal) (β : ℝ) :
    {x ∈ {y : X | f y ≠ ⊤ ∧ f y ≠ ⊥} | f x ≤ (β : EReal)} =
      {x ∈ {y : X | f y ≠ ⊤ ∧ f y ≠ ⊥} | extendedRealRealPart f x ≤ β} := by
  ext x
  constructor
  · rintro ⟨hx, hxβ⟩
    exact ⟨hx, (extendedRealRealPart_le_iff hx).2 hxβ⟩
  · rintro ⟨hx, hxβ⟩
    exact ⟨hx, (extendedRealRealPart_le_iff hx).1 hxβ⟩

/-- Membership in `effectiveEpigraph f` means belonging to the finite-value domain and lying
above the original extended-real value. -/
@[simp] theorem mem_effectiveEpigraph_iff {X : Type u} {f : X → EReal} {p : X × ℝ} :
    p ∈ effectiveEpigraph f ↔ (f p.1 ≠ ⊤ ∧ f p.1 ≠ ⊥) ∧ f p.1 ≤ p.2 := by
  constructor
  · rintro ⟨hp, hp₂⟩
    exact ⟨hp, (extendedRealRealPart_le_iff hp).1 hp₂⟩
  · rintro ⟨hp, hp₂⟩
    exact ⟨hp, (extendedRealRealPart_le_iff hp).2 hp₂⟩

/-- The effective epigraph of `f` is exactly the real epigraph of its finite real part over
the domain where its values avoid both infinities. -/
theorem effectiveEpigraph_eq_epigraph_extendedRealRealPart {X : Type u} (f : X → EReal) :
    effectiveEpigraph f =
      {p : X × ℝ | (f p.1 ≠ ⊤ ∧ f p.1 ≠ ⊥) ∧ extendedRealRealPart f p.1 ≤ p.2} := by
  rfl

/-- The effective epigraph is the intersection of the real-height epigraph with the points
whose first coordinate lies in the finite domain. -/
theorem effectiveEpigraph_eq_realEpigraph_inter {X : Type u} (f : X → EReal) :
    effectiveEpigraph f = {p : X × ℝ | p.1 ∈ finite_domain f} ∩ realEpigraph f := by
  ext ⟨x, r⟩
  refine mem_effectiveEpigraph_iff.trans ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_finite_domain_iff, mem_realEpigraph]

/-- The real-height effective epigraph of an extended-real-valued function is closed in
`X × ℝ` if its finite-value domain is closed and its finite real part is lower semicontinuous
on that domain. -/
theorem isClosed_effectiveEpigraph_of_lowerSemicontinuousOn
    {X : Type u} [TopologicalSpace X] {f : X → EReal}
    (hf_lower : LowerSemicontinuousOn (extendedRealRealPart f) (finite_domain f))
    (hdom_closed : IsClosed (finite_domain f)) :
    IsClosed (effectiveEpigraph f) := by
  rw [effectiveEpigraph_eq_epigraph_extendedRealRealPart]
  simpa only [mem_finite_domain_iff] using
    (lowerSemicontinuousOn_iff_isClosed_epigraph hdom_closed).mp hf_lower

/-- The real-height effective epigraph of an extended-real-valued function is closed in
`X × ℝ` if its finite-value domain is closed and its finite real part is continuous
on that domain. -/
theorem isClosed_effectiveEpigraph_of_continuousOn
    {X : Type u} [TopologicalSpace X] {f : X → EReal}
    (hf_cont : ContinuousOn (extendedRealRealPart f) (finite_domain f))
    (hdom_closed : IsClosed (finite_domain f)) :
    IsClosed (effectiveEpigraph f) :=
  isClosed_effectiveEpigraph_of_lowerSemicontinuousOn hf_cont.lowerSemicontinuousOn hdom_closed
