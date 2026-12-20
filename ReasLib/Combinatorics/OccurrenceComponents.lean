/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Logic.Relation
public import Mathlib.Order.Setoid.Partition
import Mathlib.Tactic

/-!
# Components of an occurrence relation

An incidence relation between symbols and words partitions the words by
chains in which consecutive words share a symbol. A symbol that occurs
belongs to a unique word component, since any two words containing it share
that symbol.

The resulting partition of symbols consists of the nonempty symbol sets
of the word components and, when nonempty, the set of all unused symbols.
-/

universe u v

public section

namespace OccurrenceComponents

variable {X : Type u} {S : Type v}

open Relation

/-- Two words are adjacent when some symbol occurs in both. -/
def sharesSymbol (occurs : X → S → Prop) : S → S → Prop :=
  fun s t ↦ ∃ x : X, occurs x s ∧ occurs x t

/-- The canonical setoid of words joined by a chain of shared symbol occurrences. -/
def wordComponents (occurs : X → S → Prop) : Setoid S :=
  EqvGen.setoid (sharesSymbol occurs)

/-- The symbols that do not occur in any word. -/
def isolatedSymbols (occurs : X → S → Prop) : Set X :=
  {x | ∀ s : S, ¬ occurs x s}

/-- The symbols occurring in at least one word of a given word family. -/
def symbolsOfWords (occurs : X → S → Prop) (A : Set S) : Set X :=
  {x | ∃ s, s ∈ A ∧ occurs x s}

/-- Two words that contain a common symbol lie in the same word component. -/
private theorem wordComponents_rel_of_occurs
    (occurs : X → S → Prop) {x : X} {s t : S} (hxs : occurs x s) (hxt : occurs x t) :
    wordComponents occurs s t :=
  EqvGen.rel _ _ ⟨x, hxs, hxt⟩

private theorem exists_word_of_not_isolated
    (occurs : X → S → Prop) {x : X} (hx : x ∉ isolatedSymbols occurs) :
    ∃ s, occurs x s := by
  have hx' : ¬ ∀ s : S, ¬ occurs x s := by
    simpa [isolatedSymbols] using hx
  by_contra h
  apply hx'
  intro s hxs
  exact h ⟨s, hxs⟩

/-- The canonical setoid of symbols lying in the same occurrence component: either both are
isolated, or they occur in words from one word component. -/
def symbolComponents (occurs : X → S → Prop) : Setoid X where
  r x y :=
    (x ∈ isolatedSymbols occurs ∧ y ∈ isolatedSymbols occurs) ∨
      ∃ s t, occurs x s ∧ occurs y t ∧ wordComponents occurs s t
  iseqv :=
    { refl := by
        intro x
        by_cases hx : x ∈ isolatedSymbols occurs
        · exact Or.inl ⟨hx, hx⟩
        · obtain ⟨s, hxs⟩ := exists_word_of_not_isolated occurs hx
          exact Or.inr ⟨s, s, hxs, hxs, (wordComponents occurs).refl s⟩
      symm := by
        intro x y hxy
        rcases hxy with ⟨hx, hy⟩ | ⟨s, t, hxs, hyt, hst⟩
        · exact Or.inl ⟨hy, hx⟩
        · exact Or.inr ⟨t, s, hyt, hxs, (wordComponents occurs).symm hst⟩
      trans := by
        intro x y z hxy hyz
        rcases hxy with ⟨hx, hy⟩ | ⟨s, t, hxs, hyt, hst⟩
        · rcases hyz with ⟨_, hz⟩ | ⟨u, v, hyu, hzv, _⟩
          · exact Or.inl ⟨hx, hz⟩
          · exact False.elim (hy u hyu)
        · rcases hyz with ⟨hy, hz⟩ | ⟨u, v, hyu, hzv, huv⟩
          · exact False.elim (hy t hyt)
          · exact Or.inr ⟨s, v, hxs, hzv, (wordComponents occurs).trans hst
              ((wordComponents occurs).trans
                (wordComponents_rel_of_occurs occurs hyt hyu) huv)⟩ }

private theorem symbolComponents_class_eq_isolatedSymbols
    (occurs : X → S → Prop) {x : X} (hx : x ∈ isolatedSymbols occurs) :
    {y | symbolComponents occurs y x} = isolatedSymbols occurs := by
  ext y
  constructor
  · intro hy
    rcases hy with ⟨hy, _⟩ | ⟨s, t, hys, hxt, _⟩
    · exact hy
    · exact False.elim (hx t hxt)
  · intro hy
    exact Or.inl ⟨hy, hx⟩

private theorem symbolComponents_class_eq_symbolsOfWords
    (occurs : X → S → Prop) {c : Set S} (hc : c ∈ (wordComponents occurs).classes) {s : S}
    (hs : s ∈ c) {x : X} (hxs : occurs x s) :
    {y | symbolComponents occurs y x} = symbolsOfWords occurs c := by
  have hc_eq : c = {t | wordComponents occurs t s} :=
    Setoid.eq_of_mem_classes hc hs (Setoid.mem_classes (wordComponents occurs) s)
      ((wordComponents occurs).refl s)
  ext y
  constructor
  · intro hy
    rcases hy with ⟨hy, hx⟩ | ⟨t, u, hyt, hxu, htu⟩
    · exact False.elim (hx s hxs)
    · refine ⟨t, ?_, hyt⟩
      have hts : wordComponents occurs t s := (wordComponents occurs).trans htu
        (wordComponents_rel_of_occurs occurs hxu hxs)
      simpa [hc_eq] using hts
  · rintro ⟨t, ht, hyt⟩
    have hts : wordComponents occurs t s := by
      simpa [hc_eq] using ht
    exact Or.inr ⟨t, s, hyt, hxs, hts⟩

/-- A symbol component is exactly the nonempty isolated-symbol set or a nonempty set of symbols
occurring in one word-component class. -/
@[simp] theorem mem_symbolComponentClasses_iff (occurs : X → S → Prop) (A : Set X) :
    A ∈ (symbolComponents occurs).classes ↔
      (A = isolatedSymbols occurs ∧ A.Nonempty) ∨
        ∃ c ∈ (wordComponents occurs).classes, A = symbolsOfWords occurs c ∧ A.Nonempty := by
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x ∈ isolatedSymbols occurs
    · left
      refine ⟨symbolComponents_class_eq_isolatedSymbols occurs hx, ?_⟩
      exact ⟨x, (symbolComponents occurs).refl x⟩
    · obtain ⟨s, hxs⟩ := exists_word_of_not_isolated occurs hx
      right
      refine ⟨{t | wordComponents occurs t s}, Setoid.mem_classes (wordComponents occurs) s,
        symbolComponents_class_eq_symbolsOfWords occurs
          (Setoid.mem_classes (wordComponents occurs) s) ((wordComponents occurs).refl s) hxs,
        ?_⟩
      exact ⟨x, Or.inr ⟨s, s, hxs, hxs, (wordComponents occurs).refl s⟩⟩
  · rintro (⟨rfl, hA⟩ | ⟨c, hc, rfl, hA⟩)
    · obtain ⟨x, hx⟩ := hA
      exact ⟨x, (symbolComponents_class_eq_isolatedSymbols occurs hx).symm⟩
    · obtain ⟨x, s, hs, hxs⟩ := hA
      exact ⟨x, (symbolComponents_class_eq_symbolsOfWords occurs hc hs hxs).symm⟩

/-- Every incidence relation induces a partition of words into shared-symbol components and a
partition of symbols into the nonempty isolated class or the nonempty symbol sets carried by those
word components. -/
-- Proof sketch: take the canonical partition of `S` into the equivalence classes of
-- `wordComponents occurs`. The isolated part of `X` is `isolatedSymbols occurs` when it is
-- nonempty, and the other symbol parts are the nonempty sets `symbolsOfWords occurs c` for word
-- classes `c`. If a symbol occurs in words from two classes, those classes are adjacent through
-- that symbol, hence equal.
theorem exists_occurrence_component_partition (occurs : X → S → Prop) :
    Setoid.IsPartition (wordComponents occurs).classes ∧
      ∃ symbolClasses : Set (Set X),
        Setoid.IsPartition symbolClasses ∧
          ∀ A, A ∈ symbolClasses ↔
            (A = isolatedSymbols occurs ∧ A.Nonempty) ∨
              ∃ c ∈ (wordComponents occurs).classes,
                A = symbolsOfWords occurs c ∧ A.Nonempty := by
  refine ⟨Setoid.isPartition_classes _, (symbolComponents occurs).classes,
    Setoid.isPartition_classes _, ?_⟩
  exact mem_symbolComponentClasses_iff occurs


end OccurrenceComponents

end
