/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Computability.RE
import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.PresentedGroup

/-!
# The word and conjugacy problems for group presentations

For a primcodable generator type, this file formulates solvability of the
word problem as computable triviality of finite signed words in the presented
group. Equivalently, membership of those words in the normal closure of the
relators is computable.

Solvability of the conjugacy problem means that conjugacy of pairs of signed
words is computable. The file also obtains a decidable conjugacy relation on
the presented group from this hypothesis.
-/

public section

universe u

namespace GroupPresentation

variable {X : Type u} [Primcodable X]

/-- A presentation has solvable word problem when the set of finite signed words
whose image in the canonical presented group is trivial is computable. -/
@[expose] def HasSolvableWordProblem (R : Set (FreeGroup X)) : Prop :=
  ComputablePred fun L : List (X × Bool) ↦ PresentedGroup.mk R (FreeGroup.mk L) = 1

/-- A presentation has solvable word problem exactly when triviality of the canonical quotient image
of a signed word is computable. -/
theorem hasSolvableWordProblem_iff_computable_mk_eq_one (R : Set (FreeGroup X)) :
    HasSolvableWordProblem R ↔
      ComputablePred fun L : List (X × Bool) ↦ PresentedGroup.mk R (FreeGroup.mk L) = 1 :=
  Iff.rfl

/-- A presentation has solvable word problem exactly when membership of a signed word in the normal
closure of the relators is computable. -/
theorem hasSolvableWordProblem_iff_computable_mem_normalClosure (R : Set (FreeGroup X)) :
    HasSolvableWordProblem R ↔
      ComputablePred fun L : List (X × Bool) ↦ FreeGroup.mk L ∈ Subgroup.normalClosure R := by
  constructor
  · intro h
    exact ComputablePred.of_eq h fun L ↦
      (PresentedGroup.mk_eq_one_iff :
        PresentedGroup.mk R (FreeGroup.mk L) = 1 ↔
          FreeGroup.mk L ∈ Subgroup.normalClosure R)
  · intro h
    exact ComputablePred.of_eq h fun L ↦
      (PresentedGroup.mk_eq_one_iff :
        PresentedGroup.mk R (FreeGroup.mk L) = 1 ↔
          FreeGroup.mk L ∈ Subgroup.normalClosure R).symm

/-- A presentation has solvable conjugacy problem when conjugacy of pairs of finite signed words in
the canonical presented group is computable. -/
@[expose] def HasSolvableConjugacyProblem (R : Set (FreeGroup X)) : Prop :=
  ComputablePred fun L : List (X × Bool) × List (X × Bool) ↦
    IsConj (PresentedGroup.mk R (FreeGroup.mk L.1)) (PresentedGroup.mk R (FreeGroup.mk L.2))

/-- A presentation has solvable conjugacy problem exactly when conjugacy of the canonical quotient
images of a pair of signed words is computable. -/
theorem hasSolvableConjugacyProblem_iff_computable_isConj_mk (R : Set (FreeGroup X)) :
    HasSolvableConjugacyProblem R ↔
      ComputablePred fun L : List (X × Bool) × List (X × Bool) ↦
        IsConj (PresentedGroup.mk R (FreeGroup.mk L.1)) (PresentedGroup.mk R (FreeGroup.mk L.2)) :=
  Iff.rfl

/-- A computable conjugacy predicate on signed word pairs gives a decider for conjugacy
in the presented group by choosing a reduced representative word for each quotient element. -/
@[implicit_reducible]
noncomputable def decidableRelIsConjOfHasSolvableConjugacyProblem
    (R : Set (FreeGroup X)) (h : HasSolvableConjugacyProblem R) :
    DecidableRel (IsConj : PresentedGroup R → PresentedGroup R → Prop) :=
  let p : List (X × Bool) × List (X × Bool) → Prop := fun L ↦
    IsConj (PresentedGroup.mk R (FreeGroup.mk L.1)) (PresentedGroup.mk R (FreeGroup.mk L.2))
  have hp : ComputablePred p := h
  let preimage := Function.surjInv (PresentedGroup.mk_surjective R)
  let rep : PresentedGroup R → List (X × Bool) := fun g ↦
    @FreeGroup.toWord X (Encodable.decidableEqOfEncodable X) (preimage g)
  have hrep : ∀ g : PresentedGroup R, PresentedGroup.mk R (FreeGroup.mk (rep g)) = g := by
    intro g
    change PresentedGroup.mk R
      (FreeGroup.mk (@FreeGroup.toWord X (Encodable.decidableEqOfEncodable X) (preimage g))) = g
    rw [@FreeGroup.mk_toWord X (Encodable.decidableEqOfEncodable X)]
    exact Function.surjInv_eq (PresentedGroup.mk_surjective R) g
  fun g g' ↦ by
    simpa only [p, hrep] using hp.choose (rep g, rep g')

end GroupPresentation
