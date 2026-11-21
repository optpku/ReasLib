module
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Defs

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

/-- If a conjugate of a length-one element becomes short after multiplying by a
    base element, then the corresponding conjugate of that base element lies
    in the base subgroup. -/
theorem conjugate_base_mem_base_range_of_mul_mem_shortSyllableConjugates
    (d : NormalWord.Transversal φ) {u h p : PushoutI φ} (a : H)
    (hu : u = p⁻¹ * h * p) (hh : syllableLength d h = 1)
    (hua : u * base φ a ∈ shortSyllableConjugates d) :
    p⁻¹ * base φ a * p ∈ (base φ).range := sorry

/-- If conjugates of non-base factor elements satisfy a non-increasing conjugate-length
condition, then either their product is short, or the second conjugator is shorter
and the resulting conjugate has the stated bounded-length form. -/
theorem mul_mem_U_or_conjugate_with_shorter_conjugator_of_conjugate_length_le
    (d : NormalWord.Transversal φ) {u v h k p q : PushoutI φ}
    (hu : u = p⁻¹ * h * p)
    (hv : v = q⁻¹ * k * q)
    (hh : ∃ μ : ι, h ∈ (of μ).range) (hhA : h ∉ (base φ).range)
    (hk : ∃ ν : ι, k ∈ (of ν).range) (hkA : k ∉ (base φ).range)
    (hshort : syllableLength d (v⁻¹ * u * v) ≤ syllableLength d u) :
    u * v ∈ shortSyllableConjugates d ∨
      syllableLength d q < syllableLength d p ∧
        syllableLength d (p * v) ≤ syllableLength d p ∧
        v⁻¹ * u * v = (p * v)⁻¹ * h * (p * v) := sorry

end

end Monoid.PushoutI
