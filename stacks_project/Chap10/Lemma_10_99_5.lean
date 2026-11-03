/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ExactSequence
public import ReasLib.LinearAlgebra.UniversallyInjective.Quotient

@[expose] public section

/-!
@stack 00MI

# Exactness of finite complexes from the closed fiber

The displayed finite complexes are organized by the canonical
`CategoryTheory.ComposableArrows` owner.  Exactness at the left endpoint is stated separately as
injectivity of the leftmost differential, because the displayed row begins with a zero object but
does not end with one.
-/

open CategoryTheory IsLocalRing

universe u v

namespace CriteriaForFlatness

section Sequence

variable {S : Type u} [CommRing S]
variable {n : ℕ} {F : Fin (n + 2) → Type v}
variable [∀ i, AddCommGroup (F i)] [∀ i, Module S (F i)]

/-- The arrow in the reversed finite row corresponding to a displayed differential
`F (i + 1) → F i`. -/
noncomputable def finiteSequenceMap
    (d : ∀ i : Fin (n + 1), F i.succ →ₗ[S] F i.castSucc) (i : Fin (n + 1)) :
    ModuleCat.of S (F i.castSucc.rev) ⟶ ModuleCat.of S (F i.succ.rev) :=
  eqToHom (congrArg (fun j ↦ ModuleCat.of S (F j)) (Fin.rev_castSucc i)) ≫
    ModuleCat.ofHom (d i.rev) ≫
    eqToHom (congrArg (fun j ↦ ModuleCat.of S (F j)) (Fin.rev_succ i).symm)

/-- The canonical composable row `F (n + 1) ⟶ ⋯ ⟶ F 0` associated to the displayed
differentials. -/
noncomputable def finiteSequence
    (d : ∀ i : Fin (n + 1), F i.succ →ₗ[S] F i.castSucc) :
    ComposableArrows (ModuleCat S) (n + 1) :=
  ComposableArrows.mkOfObjOfMapSucc
    (fun i ↦ ModuleCat.of S (F i.rev)) (finiteSequenceMap d)

end Sequence

section Reduction

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R]
variable {n : ℕ} {F : Fin (n + 2) → Type v}
variable [∀ i, AddCommGroup (F i)] [∀ i, Module S (F i)] [∀ i, Module R (F i)]
variable [∀ i, IsScalarTower R S (F i)]

/-- The arrow induced on quotients by `maximalIdeal R` from a displayed differential. -/
noncomputable def reducedFiniteSequenceMap
    (d : ∀ i : Fin (n + 1), F i.succ →ₗ[S] F i.castSucc) (i : Fin (n + 1)) :
    ModuleCat.of R
        (F i.castSucc.rev ⧸ maximalIdeal R • (⊤ : Submodule R (F i.castSucc.rev))) ⟶
      ModuleCat.of R
        (F i.succ.rev ⧸ maximalIdeal R • (⊤ : Submodule R (F i.succ.rev))) :=
  eqToHom
      (congrArg
        (fun j ↦ ModuleCat.of R (F j ⧸ maximalIdeal R • (⊤ : Submodule R (F j))))
        (Fin.rev_castSucc i)) ≫
    ModuleCat.ofHom
      (((d i.rev).restrictScalars R).quotientMapByIdeal (maximalIdeal R)) ≫
    eqToHom
      (congrArg
        (fun j ↦ ModuleCat.of R (F j ⧸ maximalIdeal R • (⊤ : Submodule R (F j))))
        (Fin.rev_succ i).symm)

variable (R) in
/-- The composable row obtained from `finiteSequence d` by reducing every term and
differential modulo `maximalIdeal R`. -/
noncomputable def reducedFiniteSequence
    (d : ∀ i : Fin (n + 1), F i.succ →ₗ[S] F i.castSucc) :
    ComposableArrows (ModuleCat R) (n + 1) :=
  ComposableArrows.mkOfObjOfMapSucc
    (fun i ↦
      ModuleCat.of R (F i.rev ⧸ maximalIdeal R • (⊤ : Submodule R (F i.rev))))
    (reducedFiniteSequenceMap d)

end Reduction

end CriteriaForFlatness

#check @CriteriaForFlatness.finiteSequence
#check @CriteriaForFlatness.reducedFiniteSequence

#print axioms CriteriaForFlatness.finiteSequence
#print axioms CriteriaForFlatness.reducedFiniteSequence

