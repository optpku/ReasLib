/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import stacks_project.Chap60.Proposition_60_21_1
public import stacks_project.Chap60.Proposition_60_17_4
public import stacks_project.Chap60.Lemma_60_17_3_Functor
public import stacks_project.Chap60.Lemma_60_20_2_Completion
public import ReasLib.AlgebraicGeometry.Crystalline.Completed.DeRham
import StacksCheckRecall

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Crystalline
open AlgebraicGeometry.Scheme.Modules
open CompletedCris
open CrystallineModuleSheaf
open CrystallineConnectionPair
open DPPolynomial.DeRham

universe u

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {A : Type u} [CommRing A] {IA : Ideal A} (γA : DividedPowers IA)
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {C : Type u} [CommRing C] [Algebra A C]
variable (hIC : Ideal.map (algebraMap A C) IA = (⊥ : Ideal C))
variable (hpnil : IsNilpotent (p : C))
variable {ι : Type u} (π : MvPolynomial ι A →ₐ[A] C)
variable (hπ : Function.Surjective π)
variable (J0 : Ideal (MvPolynomial ι A))
variable (hJ0 : J0 = RingHom.ker π.toRingHom)
variable (hIJ0 : Ideal.map (algebraMap A (MvPolynomial ι A)) IA ≤ J0)
variable (E0 : DividedPowerEnvelope IA γA (algebraMap A (MvPolynomial ι A)) J0 hIJ0)

variable [HasLimits AddCommGrpCat.{u}]

variable (I : (Spec.{u} (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec.{u} (.of A)).affineOpens, DividedPowers (I.ideal V))
variable (h_compatible :
  ∀ (V : (Spec.{u} (.of A)).affineOpens) (f : Γ(Spec (.of A), V)),
    (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen f))
      ((Spec (.of A)).presheaf.map
        (homOfLE ((Spec (.of A)).basicOpen_le f)).op).hom)
variable (s : Spec.{u} (.of A) ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (x₀ : Spec.{u} (.of C) ⟶ I.subscheme)
variable (h_p : ∀ U : (Spec.{u} (.of C)).affineOpens,
  IsNilpotent (p : Γ(Spec (.of C), U)))
variable (hI : specIdealEqOfIdealTop IA I) (hγ : specDividedPowersEq IA γA I γS)
variable (hx₀ : IsCanonicalCrisStructureMap I x₀)

/- Proposition 60.21.3: the completed de Rham complex of the module with canonical
connection corresponding to a quasi-coherent crystal computes its crystalline
derived global sections in the affine polynomial-envelope setup. -/

variable (n : ℕ)

end
