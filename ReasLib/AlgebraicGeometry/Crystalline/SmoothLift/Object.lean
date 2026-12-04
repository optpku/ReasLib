/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Crystalline.SmoothLift.DividedPowers
public import ReasLib.AlgebraicGeometry.Crystalline.Module.Coefficients

/-!
# Divided-power and coefficient imports for smooth lifts

This module brings together the closed-fibre construction for a smooth
scheme over an affine divided-power base and the sheaf imports for
crystalline coefficients. The coefficient imports provide sections of
crystalline module sheaves and families of sheaves on thickenings.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Crystalline
universe u
namespace AlgebraicGeometry.Scheme.Crystalline.SmoothLift

variable {p : ℕ} [Fact p.Prime]
variable {A : Type u} [CommRing A] {IA : Ideal A} (γA : DividedPowers IA)
variable {Y : Scheme.{u}} (yToS : Y ⟶ Spec (.of A)) [Smooth yToS]
variable (I : (Spec (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (I.ideal V))
variable (hc : ∀ (V : (Spec (.of A)).affineOpens) (a : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen a))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le a)).op).hom)
variable (hI : Scheme.Crystalline.Affine.idealCompatible IA I) (hγ : Scheme.Crystalline.Affine.dividedPowersCompatible IA γA I γS)
variable (hpnil : IsNilpotent (p : A))

end AlgebraicGeometry.Scheme.Crystalline.SmoothLift
