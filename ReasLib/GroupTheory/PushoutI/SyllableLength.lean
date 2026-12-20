/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Defs

/-!
# Syllable length in an amalgamated product

A choice of transversal gives each element a normal word. Its syllable
length is the length of the syllable list, and is zero exactly on the image
of the amalgamated subgroup.

This file defines the set of elements conjugate to a word of length at most
one, together with a predicate comparing a given conjugator's length to all
conjugators into that length range.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory* (1977), Chapter 1.
-/

public section

universe u v w

open Monoid

namespace Monoid.PushoutI

section

variable {ι : Type u} {H : Type v} {G : ι → Type w}
variable [Group H] [∀ i, Group (G i)]
variable {φ : ∀ i, H →* G i}

/-- The syllable length of a chosen normal word is the length of its syllable list. -/
abbrev NormalWord.syllableLength {d : NormalWord.Transversal φ} (w : NormalWord d) : ℕ :=
  w.toList.length

namespace NormalWord

/-- A normal word of zero syllable length has product in the range of the canonical base homomorphism. -/
theorem prod_mem_base_range_of_syllableLength_eq_zero {d : Transversal φ} {w : NormalWord d}
    (hw : syllableLength w = 0) :
    w.prod ∈ (base φ).range := by
  cases hlist : w.toList with
  | nil =>
      refine ⟨w.head, ?_⟩
      simp [prod, CoprodI.Word.prod, hlist]
  | cons g l =>
      simp [syllableLength, hlist] at hw

/-- A chosen normal word has syllable length zero exactly when its product lies in the base range. -/
theorem syllableLength_eq_zero_iff_prod_mem_base_range {d : Transversal φ} (w : NormalWord d) :
    syllableLength w = 0 ↔ w.prod ∈ (base φ).range := by
  constructor
  · exact prod_mem_base_range_of_syllableLength_eq_zero
  · rintro ⟨h, hh⟩
    have hw : w = h • (empty : NormalWord d) := by
      apply prod_injective
      simp [hh]
    rw [hw]
    simp [syllableLength, base_smul_def', empty]

end NormalWord

/-- The syllable length of a pushout element transported through a chosen normal form. -/
noncomputable abbrev syllableLength (d : NormalWord.Transversal φ) (u : PushoutI φ) : ℕ :=
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : ∀ i, DecidableEq (G i) := fun i ↦ Classical.decEq (G i)
  let w : NormalWord d := NormalWord.equiv u
  w.syllableLength

/-- The transported syllable length is zero exactly on the range of the base homomorphism. -/
theorem syllableLength_eq_zero_iff_mem_base_range
    (d : NormalWord.Transversal φ) (u : PushoutI φ) :
    syllableLength d u = 0 ↔ u ∈ (base φ).range := by
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : ∀ i, DecidableEq (G i) := fun i ↦ Classical.decEq (G i)
  let w : NormalWord d := NormalWord.equiv u
  have hwprod : w.prod = u := by
    change NormalWord.equiv.symm (NormalWord.equiv u) = u
    exact Equiv.symm_apply_apply NormalWord.equiv u
  simpa [syllableLength, w, hwprod] using
    NormalWord.syllableLength_eq_zero_iff_prod_mem_base_range w

/-- The subset of pushout elements conjugate to an element of syllable length at most one. -/
def shortSyllableConjugates (d : NormalWord.Transversal φ) : Set (PushoutI φ) :=
  {u | ∃ h : PushoutI φ, syllableLength d h ≤ 1 ∧ IsConj u h}

/-- An element conjugate to a short element belongs to the corresponding short-conjugate subset. -/
theorem mem_shortSyllableConjugates_of_eq_conjugate_of_syllableLength_le_one
    (d : NormalWord.Transversal φ) {u h p : PushoutI φ} (hu : u = p⁻¹ * h * p)
    (hh : syllableLength d h ≤ 1) :
    u ∈ shortSyllableConjugates d := by
  refine ⟨h, hh, ?_⟩
  rw [isConj_iff]
  refine ⟨p, ?_⟩
  simp [hu, mul_assoc]

/-- The conjugator has least syllable length among conjugators to elements of
syllable length at most one. -/
def IsShortestSyllableConjugator (d : NormalWord.Transversal φ) (u p : PushoutI φ) : Prop :=
  ∀ (q k : PushoutI φ), u = q⁻¹ * k * q → syllableLength d k ≤ 1 →
    syllableLength d p ≤ syllableLength d q

end

end Monoid.PushoutI
