/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Module.Coefficients
public import ReasLib.Algebra.Category.Ring.Limits
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.ScalarComparison

/-!
# Base rings for crystalline sections

The coefficient ring attached to a base scheme is its ring of global functions,
lifted to the universe of crystalline coefficients. A morphism of base schemes
acts contravariantly on these rings by pullback of global functions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Crystalline

universe u

namespace CrystallineCoefficients

variable {S X : Scheme.{u}} (I : S.IdealSheafData)
variable (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
variable (hc : ∀ (V : S.affineOpens) (f : Γ(S, V)),
  (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
    (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
variable (x₀ : X ⟶ I.subscheme)
variable (p : ℕ) [Fact p.Prime]
variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (hp : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))

/-- The base ring, lifted only to match the crystalline coefficient universe. -/
abbrev baseRing (S : Scheme.{u}) := ULift.{u + 1} Γ(S, ⊤)

/-- The base-ring map is the universe lift of pullback of global functions. -/
noncomputable def baseRingMap {S' : Scheme.{u}} (g : S ⟶ S') :
    baseRing S' →+* baseRing S :=
  ULift.ringEquiv.symm.toRingHom.comp
    ((Scheme.Hom.appTop g).hom.comp ULift.ringEquiv.toRingHom)

end CrystallineCoefficients
