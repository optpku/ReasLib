/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Cech.Cover.Affine
public import ReasLib.AlgebraicGeometry.Crystalline.Cech.Comparison
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Polynomial presentations for affine crystalline cohomology

This module reexports the affine Čech cover and comparison infrastructure used
with a surjective polynomial presentation of the coordinate algebra. It also
exports the homology sequence for distinguished triangles in the derived category.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Crystalline AlgebraicGeometry.Scheme.Modules
open CrystallineModuleSheaf CechCrisCover CechCrisEnvelope
open DividedPowers.PAdic

universe u

namespace AlgebraicGeometry.Scheme.Crystalline.Affine

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {A : Type u} [CommRing A]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {C : Type u} [CommRing C] [Algebra A C]
variable {IA : Ideal A} (γA : DividedPowers IA)
variable {I : (Spec.{u} (.of A)).IdealSheafData}
variable {γS : ∀ V : (Spec.{u} (.of A)).affineOpens, DividedPowers (I.ideal V)}
variable {h_compatible :
    ∀ (V : (Spec.{u} (.of A)).affineOpens) (f : Γ(Spec (.of A), V)),
      (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen f))
        ((Spec (.of A)).presheaf.map
          (homOfLE ((Spec (.of A)).basicOpen_le f)).op).hom}
variable (x₀ : Spec.{u} (.of C) ⟶ I.subscheme)
variable (hx₀ : structureMapCompatible I x₀)
variable {ι : Type u} (π : MvPolynomial ι A →ₐ[A] C) (hπ : Function.Surjective π)

variable (s : Spec.{u} (.of A) ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (h_p : ∀ U : (Spec.{u} (.of C)).affineOpens,
  IsNilpotent (p : Γ(Spec (.of C), U)))
variable (hI : idealCompatible IA I) (hγ : dividedPowersCompatible IA γA I γS)

end AlgebraicGeometry.Scheme.Crystalline.Affine
