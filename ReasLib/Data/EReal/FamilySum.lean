module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

open scoped BigOperators

universe u v

namespace ERealFunction

variable {H : Type u} {I : Type v}

/-- For a family of extended-real-valued functions, `nonemptyFinitePartialSums f x` is the set of
all finite nonempty partial sums of the values `f i x`. -/
def nonemptyFinitePartialSums (f : I → H → EReal) (x : H) : Set EReal :=
  Set.range
    (fun J : {s : Finset I // s.Nonempty} ↦ Finset.sum (J : Finset I) (fun i ↦ f i x))

/-- The pointwise sum of a family of extended-real-valued functions is the ordinary sum for a
finite index type and the supremum of the nonempty finite partial sums for an infinite index type. -/
noncomputable def familySum (f : I → H → EReal) : H → EReal :=
  by
    classical
    exact
      if hI : Finite I then
        fun x ↦ Finset.sum (@Finset.univ I (@Fintype.ofFinite I hI)) (fun i ↦ f i x)
      else
        fun x ↦ sSup (nonemptyFinitePartialSums f x)

/-- For an infinite index type, `familySum` is the pointwise supremum of the nonempty finite
partial sums. -/
theorem familySum_of_infinite (f : I → H → EReal) (hI : ¬ Finite I) :
    familySum f = fun x ↦ sSup (nonemptyFinitePartialSums f x) := by
  -- The infinite branch of the defining `if` is selected directly.
  classical
  unfold familySum
  by_cases h : Finite I
  · exact (hI h).elim
  · simp [h]

/-- For a finite index type, `familySum` is the usual finite pointwise sum. -/
theorem familySum_of_finite (f : I → H → EReal) [Finite I] :
    familySum f = (let _ : Fintype I := Fintype.ofFinite I; fun x ↦ ∑ i, f i x) := by
  -- The finite branch of the defining `if` is selected directly.
  classical
  unfold familySum
  by_cases h : Finite I
  · simp [h]
  · exact (h inferInstance).elim

/-- For an infinite index type, `familySum` is the indexed supremum of its nonempty
finite partial sums. -/
lemma familySum_eq_iSup_nonemptyFinitePartialSums (f : I → H → EReal) (hI : ¬ Finite I) :
    familySum f = fun x ↦
      ⨆ J : {s : Finset I // s.Nonempty}, Finset.sum (J : Finset I) (fun i ↦ f i x) := by
  -- Rewrite the defining `sSup` as an indexed supremum over the subtype of nonempty finite sets.
  rw [familySum_of_infinite f hI]
  ext x
  rw [nonemptyFinitePartialSums, sSup_range]

end ERealFunction
