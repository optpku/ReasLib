/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Order.LocalExtr

/-!
# Constrained local minima

A constrained local minimum belongs to the feasible set and has value no greater
than that of every sufficiently nearby feasible point. A strict local minimum
on the set requires a strict inequality at every distinct sufficiently nearby
feasible point. The strict condition implies constrained local minimality.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 8.
-/

public section

open scoped Topology

variable {X : Type*} [TopologicalSpace X]
variable {α : Type*} [Preorder α]

/-- A constrained local minimizer of `f` on `s` is a point `a ∈ s` such that `f a ≤ f x`
for all sufficiently nearby points `x ∈ s`. -/
@[expose] def IsConstrainedLocalMinOn (f : X → α) (s : Set X) (a : X) : Prop :=
  a ∈ s ∧ IsLocalMinOn f s a

/-- Constrained local minimality is equivalent to feasibility and local minimality on the set. -/
theorem isConstrainedLocalMinOn_iff
    (f : X → α) (s : Set X) (a : X) :
    IsConstrainedLocalMinOn f s a ↔
      a ∈ s ∧ IsLocalMinOn f s a :=
  Iff.rfl

/-- A constrained local minimizer on `s` is feasible. -/
theorem IsConstrainedLocalMinOn.mem
    {f : X → α} {s : Set X} {a : X} (h : IsConstrainedLocalMinOn f s a) :
    a ∈ s :=
  h.1

/-- A constrained local minimizer on `s` has value at most that of every sufficiently nearby point of the set. -/
theorem IsConstrainedLocalMinOn.isLocalMinOn
    {f : X → α} {s : Set X} {a : X} (h : IsConstrainedLocalMinOn f s a) :
    IsLocalMinOn f s a :=
  h.2

/-- A strict local minimizer on `s` is a feasible point `a`
whose value is strictly smaller than the value at every distinct nearby feasible point. -/
@[expose] def IsStrictLocalMinOn (f : X → α) (s : Set X) (a : X) : Prop :=
  a ∈ s ∧ ∀ᶠ x in 𝓝[s \ {a}] a, f a < f x

/-- Strict local minimality on a set is equivalent to feasibility and eventual strict comparison
on the punctured neighborhood within the set. -/
theorem isStrictLocalMinOn_iff
    (f : X → α) (s : Set X) (a : X) :
    IsStrictLocalMinOn f s a ↔
      a ∈ s ∧ ∀ᶠ x in 𝓝[s \ {a}] a, f a < f x :=
  Iff.rfl

/-- A strict local minimizer on `s` is feasible. -/
theorem IsStrictLocalMinOn.mem
    {f : X → α} {s : Set X} {a : X} (h : IsStrictLocalMinOn f s a) :
    a ∈ s :=
  h.1

/-- Near a strict local minimizer on `s`, every distinct feasible point has strictly larger
value. -/
theorem IsStrictLocalMinOn.eventually_lt
    {f : X → α} {s : Set X} {a : X} (h : IsStrictLocalMinOn f s a) :
    ∀ᶠ x in 𝓝[s \ {a}] a, f a < f x :=
  h.2

/-- A strict local minimizer on `s` is, in particular, a local minimizer on `s`. -/
theorem IsStrictLocalMinOn.isLocalMinOn
    {f : X → α} {s : Set X} {a : X} (h : IsStrictLocalMinOn f s a) :
    IsLocalMinOn f s a := by
  have hle : ∀ᶠ x in 𝓝[s \ {a}] a, f a ≤ f x :=
    h.eventually_lt.mono fun _ hx ↦ le_of_lt hx
  have hself : ∀ᶠ x in pure a, f a ≤ f x := by
    simp
  change {x | f a ≤ f x} ∈ 𝓝[s] a
  rw [← Set.insert_eq_of_mem h.mem, ← Set.insert_sdiff_singleton, nhdsWithin_insert]
  exact Filter.mem_sup.2 ⟨hself, hle⟩

/-- A strict local minimizer on `s` is, in particular, a constrained local minimizer on `s`. -/
theorem IsStrictLocalMinOn.isConstrainedLocalMinOn
    {f : X → α} {s : Set X} {a : X} (h : IsStrictLocalMinOn f s a) :
    IsConstrainedLocalMinOn f s a :=
  ⟨h.mem, h.isLocalMinOn⟩
