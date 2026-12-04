/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Crystalline.Cech.Alternating
public import ReasLib.AlgebraicGeometry.Crystalline.Cohomology.BaseSections
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Ordered Čech indices and crystalline base coefficients

This module reexports the strictly increasing tuples of cover indices used
in the alternating crystalline Čech construction. It also exports the
crystalline base coefficient ring and its maps induced by pullback of
global functions.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CrystallineModuleSheaf CrystallineCoefficients CechCrisCover
open AlgebraicGeometry.Scheme.Crystalline
universe u
namespace CrystallineAlternatingComparison

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {IA : Ideal A} {γA : DividedPowers IA}
variable {I : (Spec.{u} (.of A)).IdealSheafData}
variable {γS : ∀ V : (Spec.{u} (.of A)).affineOpens, DividedPowers (I.ideal V)}
variable {hc : ∀ (V : (Spec.{u} (.of A)).affineOpens) (a : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen a))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le a)).op).hom}
variable {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme} {c : CechCrisCover x₀}

variable (s : Spec.{u} (.of A) ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (hp : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))
variable (hI : Affine.idealCompatible IA I) (hγ : Affine.dividedPowersCompatible IA γA I γS)

variable [LinearOrder c.Λ] [Fintype c.Λ]

end CrystallineAlternatingComparison
