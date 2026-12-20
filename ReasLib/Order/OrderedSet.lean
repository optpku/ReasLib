/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Bounds.Defs

/-!
# Ordered sets and their bounds

A bundled strict total order on a type, together with the associated weak order, upper and lower
bounds, least upper bounds, greatest lower bounds, and the least-upper-bound property.
-/

@[expose] public section OrderedSets

universe u

/-- An ordered set is a type equipped with an irreflexive, transitive relation that satisfies
trichotomy. -/
public structure OrderedSet (α : Type u) where
  lt : α → α → Prop
  trichotomous : ∀ x y, lt x y ∨ x = y ∨ lt y x
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z

/-- The weak order obtained from the strict order of an ordered set by adjoining equality. -/
public def OrderedSet.le {α : Type u} (S : OrderedSet α) (x y : α) : Prop :=
  S.lt x y ∨ x = y

/-- The strict order of an ordered set is a strict total order. -/
public theorem OrderedSet.toStrictTotalOrder {α : Type u} (S : OrderedSet α) :
    IsStrictTotalOrder α S.lt := by
  refine { trichotomous := ?_, irrefl := S.irrefl, trans := ?_ }
  · intro a b hab hba
    rcases S.trichotomous a b with h | h | h
    · exact (hab h).elim
    · exact h
    · exact (hba h).elim
  intro a b c h1 h2
  exact S.trans h1 h2

/-- A strict total order determines an ordered set. -/
public def OrderedSet.ofStrictTotalOrder {α : Type u} {lt : α → α → Prop}
    (h : IsStrictTotalOrder α lt) : OrderedSet α := by
  refine { lt := lt, trichotomous := ?_, irrefl := ?_, trans := ?_ }
  · intro a b
    by_cases hab : lt a b
    · exact Or.inl hab
    by_cases hba : lt b a
    · exact Or.inr (Or.inr hba)
    · exact Or.inr (Or.inl (h.trichotomous a b hab hba))
  · exact h.irrefl
  · intro x y z hxy hyz
    exact h.trans x y z hxy hyz

namespace OrderedSet

variable {α : Type u} (S : OrderedSet α) (E : Set α)

/-- An element of an ordered set is an upper bound of a set when every member is weakly at most
that element. -/
public def IsUpperBound (b : α) : Prop :=
  ∀ ⦃x⦄, x ∈ E → S.le x b

/-- An element of an ordered set is a lower bound of a set when every member is weakly at least
that element. -/
public def IsLowerBound (b : α) : Prop :=
  ∀ ⦃x⦄, x ∈ E → S.le b x

/-- A set in an ordered set is bounded above when it admits an upper bound. -/
public def BoundedAbove : Prop :=
  ∃ b, IsUpperBound (S := S) (E := E) b

/-- A set in an ordered set is bounded below when it admits a lower bound. -/
public def BoundedBelow : Prop :=
  ∃ b, IsLowerBound (S := S) (E := E) b

/-- An upper bound is least when it is weakly at most every upper bound. -/
public def IsLeastUpperBound (b₀ : α) : Prop :=
  IsUpperBound (S := S) (E := E) b₀ ∧
    ∀ b, IsUpperBound (S := S) (E := E) b → S.le b₀ b

/-- A lower bound is greatest when it is weakly at least every lower bound. -/
public def IsGreatestLowerBound (b₀ : α) : Prop :=
  IsLowerBound (S := S) (E := E) b₀ ∧
    ∀ b, IsLowerBound (S := S) (E := E) b → S.le b b₀

/-- A set is bounded when it is bounded both above and below. -/
public def Bounded : Prop :=
  BoundedAbove (S := S) (E := E) ∧ BoundedBelow (S := S) (E := E)

/-- The chosen least upper bound of a set that has one. -/
public noncomputable def supremum (h : ∃ b₀, IsLeastUpperBound (S := S) (E := E) b₀) :
    α :=
  Classical.choose h

/-- The chosen greatest lower bound of a set that has one. -/
public noncomputable def infimum (h : ∃ b₀, IsGreatestLowerBound (S := S) (E := E) b₀) :
    α :=
  Classical.choose h

/-- The chosen least upper bound is a least upper bound. -/
public lemma supremum_spec (h : ∃ b₀, IsLeastUpperBound (S := S) (E := E) b₀) :
    IsLeastUpperBound (S := S) (E := E) (supremum (S := S) (E := E) h) := by
  classical
  simpa [supremum] using Classical.choose_spec h

/-- The chosen greatest lower bound is a greatest lower bound. -/
public lemma infimum_spec (h : ∃ b₀, IsGreatestLowerBound (S := S) (E := E) b₀) :
    IsGreatestLowerBound (S := S) (E := E) (infimum (S := S) (E := E) h) := by
  classical
  simpa [infimum] using Classical.choose_spec h

/-- An ordered set has the least-upper-bound property when every nonempty set that is bounded
above has a least upper bound. -/
public def LeastUpperBoundProperty : Prop :=
  ∀ {E : Set α}, E.Nonempty →
    BoundedAbove (S := S) (E := E) →
    ∃ b₀, IsLeastUpperBound (S := S) (E := E) b₀

section ComparisonWithMathlib

variable [Preorder α]

/-- When the weak order of an ordered set agrees with an ambient preorder, bounded above
coincides with `BddAbove`. -/
public lemma boundedAbove_iff_bddAbove (hle : ∀ x y, S.le x y ↔ x ≤ y) :
    BoundedAbove (S := S) (E := E) ↔ BddAbove E := by
  constructor
  · intro h
    rcases h with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    intro x hx
    exact (hle x b).1 (hb hx)
  · intro h
    rcases h with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    intro x hx
    exact (hle x b).2 (hb hx)

/-- When the weak order of an ordered set agrees with an ambient preorder, bounded below
coincides with `BddBelow`. -/
public lemma boundedBelow_iff_bddBelow (hle : ∀ x y, S.le x y ↔ x ≤ y) :
    BoundedBelow (S := S) (E := E) ↔ BddBelow E := by
  constructor
  · intro h
    rcases h with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    intro x hx
    exact (hle b x).1 (hb hx)
  · intro h
    rcases h with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    intro x hx
    exact (hle b x).2 (hb hx)

/-- When the weak order of an ordered set agrees with an ambient preorder, being a least upper
bound coincides with `IsLUB`. -/
public lemma leastUpperBound_iff_isLUB {b₀ : α} (hle : ∀ x y, S.le x y ↔ x ≤ y) :
    IsLeastUpperBound (S := S) (E := E) b₀ ↔ IsLUB E b₀ := by
  constructor
  · intro h
    rcases h with ⟨hUpper, hLeast⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      exact (hle x b₀).1 (hUpper hx)
    · intro b hb
      have hb' : IsUpperBound (S := S) (E := E) b := by
        intro x hx
        exact (hle x b).2 (hb hx)
      exact (hle b₀ b).1 (hLeast b hb')
  · intro h
    rcases h with ⟨hUpper, hLeast⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      exact (hle x b₀).2 (hUpper hx)
    · intro b hb
      have hb' : b ∈ upperBounds E := by
        intro x hx
        exact (hle x b).1 (hb hx)
      exact (hle b₀ b).2 (hLeast hb')

/-- When the weak order of an ordered set agrees with an ambient preorder, being a greatest lower
bound coincides with `IsGLB`. -/
public lemma greatestLowerBound_iff_isGLB {b₀ : α} (hle : ∀ x y, S.le x y ↔ x ≤ y) :
    IsGreatestLowerBound (S := S) (E := E) b₀ ↔ IsGLB E b₀ := by
  constructor
  · intro h
    rcases h with ⟨hLower, hGreatest⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      exact (hle b₀ x).1 (hLower hx)
    · intro b hb
      have hb' : IsLowerBound (S := S) (E := E) b := by
        intro x hx
        exact (hle b x).2 (hb hx)
      exact (hle b b₀).1 (hGreatest b hb')
  · intro h
    rcases h with ⟨hLower, hGreatest⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      exact (hle b₀ x).2 (hLower hx)
    · intro b hb
      have hb' : b ∈ lowerBounds E := by
        intro x hx
        exact (hle b x).1 (hb hx)
      exact (hle b b₀).2 (hGreatest hb')

/-- When the weak order of an ordered set agrees with an ambient preorder, the
least-upper-bound property is equivalent to the existence of a `IsLUB` for every nonempty
`BddAbove` set. -/
public lemma leastUpperBoundProperty_iff (hle : ∀ x y, S.le x y ↔ x ≤ y) :
    LeastUpperBoundProperty (S := S) ↔
      ∀ {E : Set α}, E.Nonempty → BddAbove E → ∃ b₀, IsLUB E b₀ := by
  constructor
  · intro h E hE hB
    have hB' : BoundedAbove (S := S) (E := E) :=
      (boundedAbove_iff_bddAbove (S := S) (E := E) (hle := hle)).2 hB
    obtain ⟨b₀, hb₀⟩ := h hE hB'
    exact ⟨b₀, (leastUpperBound_iff_isLUB (S := S) (E := E) (hle := hle)).1 hb₀⟩
  · intro h E hE hB
    have hB' : BddAbove E :=
      (boundedAbove_iff_bddAbove (S := S) (E := E) (hle := hle)).1 hB
    obtain ⟨b₀, hb₀⟩ := h hE hB'
    exact ⟨b₀, (leastUpperBound_iff_isLUB (S := S) (E := E) (hle := hle)).2 hb₀⟩

end ComparisonWithMathlib

end OrderedSet

end OrderedSets
