module

public import Mathlib.Algebra.Notation.Support
public import Mathlib.Data.Set.Card
public import Mathlib.InformationTheory.Hamming

@[expose] public section

variable {ι : Type*}
variable {α : Type*} [Zero α]

/-- The set of functions with at most `s` nonzero coordinates, measured by extended support
cardinality so that infinite support exceeds every natural bound. -/
def sSparseVectors (s : ℕ) : Set (ι → α) :=
  {x | (Function.support x).encard ≤ s}

/-- A function is `s`-sparse exactly when its support has cardinality at most `s`. -/
@[simp]
theorem mem_sSparseVectors_iff (s : ℕ) (x : ι → α) :
    x ∈ sSparseVectors s ↔ (Function.support x).encard ≤ s :=
  Iff.rfl

section Finite

variable [Fintype ι] [DecidableEq α]

/-- On a finite index type, the extended cardinality of a function's support equals its Hamming
norm, coerced from the natural numbers. -/
theorem support_encard_eq_hammingNorm (x : ι → α) :
    (Function.support x).encard = hammingNorm x := by
  classical
  rw [Set.encard_eq_coe_toFinset_card, hammingNorm]
  congr
  ext i
  rw [Set.mem_toFinset]
  simp [Function.support]

/-- The Hamming count is the cardinality of the complement
of the set of vanishing coordinates. -/
theorem hammingNorm_eq_card_sub_card_zeros
    (point : ι → α) (zeros : Finset ι) (hzeros : ∀ i, point i = 0 ↔ i ∈ zeros) :
    hammingNorm point = Fintype.card ι - zeros.card := by
  classical
  -- Identify the zero filter and subtract its cardinality from the total.
  have hz : Finset.univ.filter (fun i ↦ point i = 0) = zeros := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hzeros i]
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (fun i ↦ point i = 0)
  rw [hz, Finset.card_univ] at hcard
  have hsum : zeros.card + hammingNorm point = Fintype.card ι := hcard
  omega

/-- On a finite index type, a function is `s`-sparse exactly when its Hamming norm is at most
`s`. -/
@[simp]
theorem mem_sSparseVectors_iff_hammingNorm_le (s : ℕ) (x : ι → α) :
    x ∈ sSparseVectors s ↔ hammingNorm x ≤ s := by
  rw [mem_sSparseVectors_iff, support_encard_eq_hammingNorm]
  simp

end Finite

end
