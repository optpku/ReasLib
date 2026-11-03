/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Crystalline.Completed.SmoothLiftCoefficients
public import ReasLib.AlgebraicGeometry.Crystalline.Cohomology.AffineBase
public import ReasLib.AlgebraicGeometry.Crystalline.PPower
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.RingTheory.Noetherian.Defs

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Crystalline
open CrystallineModuleSheaf CrystallineCoefficients

universe u

namespace AlgebraicGeometry.Scheme.Crystalline.Complete

variable (p : ℕ) [Fact p.Prime] {A : Type u} [CommRing A]
variable [IsAdicComplete (Ideal.span {(p : A)}) A]
variable {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A))
variable {IA : Ideal A} (I : (Spec (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (I.ideal V))
variable (hc : ∀ (V : (Spec (.of A)).affineOpens) (a : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen a))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le a)).op).hom)
variable (hI : Affine.idealCompatible IA I)
variable (hpI : IsNilpotent (Ideal.Quotient.mk IA (p : A)))

end AlgebraicGeometry.Scheme.Crystalline.Complete

open AlgebraicGeometry.Scheme.Modules.DeRham
namespace AlgebraicGeometry.Scheme.Crystalline.Complete

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
variable [hNoetherian : IsNoetherianRing A]
variable [hComplete : IsAdicComplete (Ideal.span {(p : A)}) A]
variable {IA : Ideal A} (γA : DividedPowers IA)
variable {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A)) [hSmooth : Smooth f] [hProper : IsProper f]
variable (I : (Spec (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (I.ideal V))
variable (hc : ∀ (V : (Spec (.of A)).affineOpens) (a : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen a))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le a)).op).hom)
variable (hI : Affine.idealCompatible IA I) (hγ : Affine.dividedPowersCompatible IA γA I γS)
variable (hpI : IsNilpotent (Ideal.Quotient.mk IA (p : A)))

end AlgebraicGeometry.Scheme.Crystalline.Complete
