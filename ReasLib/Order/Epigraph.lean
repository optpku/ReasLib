module

public import Mathlib.Data.Set.Defs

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
