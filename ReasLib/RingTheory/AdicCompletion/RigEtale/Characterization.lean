/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.RigEtale
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.Derived
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.InverseSystem
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.Fitting

/-!
# Characterization of rig-étale algebras

For a topologically finite type algebra over a Noetherian pair, rig-étaleness
is equivalent to annihilation of the completed naive cotangent object or its
homology, uniform annihilation at positive adic stages, full-size relation
and Jacobian conditions, and power containment in the Jacobian and Cramer ideals.
-/

open CategoryTheory

@[expose] public section

noncomputable section

universe u

namespace Algebra.NaiveCotangent.Adic
namespace Presentation

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {I : Ideal A} {ι : Type u}

/-- Multiplication by every element of `I ^ c` is zero on
`naiveCotangentObject I P` in `D(B)`. -/
def powSmulIdEqZero [Fintype ι] (P : Presentation A B I ι) (c : ℕ) : Prop :=
  ∀ a ∈ I ^ c, (algebraMap A B a) • 𝟙 (naiveCotangentObject I P) = 0

/-- The extended power `I ^ c` annihilates homology of `naiveCotangent I P` in
homological degrees `1` and `0`. -/
def homologyAnnihilated [Fintype ι] (P : Presentation A B I ι) (c : ℕ) : Prop :=
  (I ^ c).map (algebraMap A B) ≤
      Module.annihilator B ((naiveCotangent I P).homology 1 : Type u) ∧
    (I ^ c).map (algebraMap A B) ≤
      Module.annihilator B ((naiveCotangent I P).homology 0 : Type u)

/-- For every `a ∈ I`, some power `a ^ c` annihilates
`H_0(naiveCotangent I P)` and `r = Fintype.card ι` kernel elements satisfy the
completed relation condition. -/
def existsRelationGenerators [Fintype ι] (P : Presentation A B I ι) : Prop :=
  ∀ a ∈ I, ∃ c : ℕ,
    algebraMap A B (a ^ c) ∈
        Module.annihilator B ((naiveCotangent I P).homology 0 : Type u) ∧
      ∃ fs : Fin (Fintype.card ι) → P.ker,
        relationCondition P (algebraMap A B (a ^ c)) fs

/-- For every `a ∈ I`, some power `a ^ c` is elementary for a square completed
Jacobian minor on `r = Fintype.card ι` relations and columns. -/
def existsElementarySquare [Fintype ι] (P : Presentation A B I ι) : Prop :=
  ∀ a ∈ I, ∃ (c : ℕ) (fs : Fin (Fintype.card ι) → P.ker)
      (cols : Fin (Fintype.card ι) ↪ ι),
    IsElementaryFor P (algebraMap A B (a ^ c)) fs cols

/-- Some extended power `I ^ c` is contained in both the Jacobian ideal and the
Cramer ideal. -/
def fittingContainsPow [Fintype ι] (P : Presentation A B I ι) : Prop :=
  ∃ c : ℕ,
    (I ^ c).map (algebraMap A B) ≤ P.jacobianIdeal ∧
      (I ^ c).map (algebraMap A B) ≤ P.cramerIdeal

end Presentation
end Algebra.NaiveCotangent.Adic

open Algebra.NaiveCotangent.Adic

