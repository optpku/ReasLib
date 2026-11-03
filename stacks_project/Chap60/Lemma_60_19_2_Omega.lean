/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Kaehler.Basic
public import stacks_project.Chap60.Lemma_60_16_1_AdicCompletion
public import stacks_project.Chap60.Lemma_60_17_1_Coprojection
public import stacks_project.Chap60.«60_17_0_5»

@[expose] public section

open CategoryTheory Opposite Function
open SimplexCategory.Hom
open ModuleCat

noncomputable section

universe u

/-- Reindexing of iterated tensor-power stages along a map of simplex indices. -/
def tensorPowerReindex (A : Type u) [CommRing A] (ι : Type u) :
    (n : ℕ) → (m : ℕ) → (Fin (n + 1) → Fin (m + 1)) →
      tensorPowerCarrier A ι n →ₐ[A] tensorPowerCarrier A ι m
  | 0, m, σ => tensorPowerSlot A ι m (σ 0)
  | n + 1, m, σ =>
      let previous := tensorPowerStage A ι n
      -- Local instance justification (defeq pin): recursively stored structures are needed to form the next tensor stage.
      letI : CommRing previous.carrier := previous.commRing
      -- Local instance justification (defeq pin): recursively stored structures are needed to form the next tensor stage.
      letI : Algebra A previous.carrier := previous.algebra
      Algebra.TensorProduct.productMap (tensorPowerSlot A ι m (σ 0))
        (tensorPowerReindex A ι n m (fun i : Fin (n + 1) ↦ σ i.succ))

/-- Degree-zero reindexing is the indicated tensor-power slot. -/
theorem tensorPowerReindex_zero (A : Type u) [CommRing A] (ι : Type u)
    (m : ℕ) (σ : Fin 1 → Fin (m + 1)) :
    tensorPowerReindex A ι 0 m σ = tensorPowerSlot A ι m (σ 0) :=
  rfl

section CrystallineDStar

variable {A : Type u} [CommRing A]
variable (p : ℕ) [Fact (Nat.Prime p)]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable (I : Ideal A) (γ : DividedPowers I)
variable {C : Type u} [CommRing C] [Algebra A C]
variable {ι : Type u} (π : MvPolynomial ι A →ₐ[A] C)
variable (hπ : Function.Surjective π)
variable (hIC : Ideal.map (algebraMap A C) I = (⊥ : Ideal C))
variable (hpnil : IsNilpotent (p : C))
variable (J : (n : ℕ) → Ideal (tensorPowerCarrier A ι n))
variable (hJ : ∀ n, J n = RingHom.ker (tensorPowerAlgHom π n).toRingHom)
variable (hIJ : ∀ n, Ideal.map (algebraMap A (tensorPowerCarrier A ι n)) I ≤ J n)
variable (E : (n : ℕ) →
    DividedPowerEnvelope I γ (algebraMap A (tensorPowerCarrier A ι n)) (J n) (hIJ n))

end CrystallineDStar

