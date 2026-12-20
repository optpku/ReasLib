/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Set.Defs

/-!
# Epigraphs and hypographs over a set

The epigraph of a function over a set consists of pairs with base point in that set
and height at least the function value. The hypograph reverses the height inequality.
Both constructions and their membership lemmas need only a relation `≤` on the
codomain.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Section 1.3.
-/

@[expose] public section

namespace Function

universe u v

variable {E : Type u} {α : Type v} [LE α]

/-- The epigraph of `f` over `s` consists of pairs whose base point belongs to `s`
and whose height is at least the value of `f` at that point. -/
def epigraphOn (s : Set E) (f : E → α) : Set (E × α) :=
  {p | p.1 ∈ s ∧ f p.1 ≤ p.2}

/-- Membership in the epigraph over `s` means that the base point lies in `s`
and the height is at least the function value. -/
@[simp] theorem mem_epigraphOn {s : Set E} {f : E → α} {p : E × α} :
    p ∈ epigraphOn s f ↔ p.1 ∈ s ∧ f p.1 ≤ p.2 :=
  Iff.rfl

/-- The hypograph of `f` over `s` consists of pairs whose base point belongs to `s`
and whose height is at most the value of `f` at that point. -/
def hypographOn (s : Set E) (f : E → α) : Set (E × α) :=
  {p | p.1 ∈ s ∧ p.2 ≤ f p.1}

/-- Membership in the hypograph over `s` means that the base point lies in `s`
and the height is at most the function value. -/
@[simp] theorem mem_hypographOn {s : Set E} {f : E → α} {p : E × α} :
    p ∈ hypographOn s f ↔ p.1 ∈ s ∧ p.2 ≤ f p.1 :=
  Iff.rfl

end Function
