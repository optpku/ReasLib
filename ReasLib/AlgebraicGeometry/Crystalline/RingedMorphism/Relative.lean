/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Module.Coefficients
public import ReasLib.AlgebraicGeometry.Crystalline.Cohomology.BaseSections
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Adjunction
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Composition
public import ReasLib.AlgebraicGeometry.Crystalline.Functoriality
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfSite
public import ReasLib.AlgebraicGeometry.Crystalline.Topos
public import ReasLib.AlgebraicGeometry.Crystalline.RingedMorphism

/-!
# Relative setup for crystalline ringed morphisms

The setup considers two schemes over the closed subschemes of divided-power bases
over `ℤ₍ₚ₎`, with `p` nilpotent on the affine opens of both schemes. It records the
compatibility of a map of the schemes with the map of closed fibres, and of the
base pullback on affine sections with the chosen divided powers. The imports
provide ringed-topos morphisms and derived scalar extension for crystalline coefficients.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Crystalline CrystallineCoefficients
open ComplexShape

universe u

namespace CrystallineRingedGeometry

variable {S X : Scheme.{u}} (I : S.IdealSheafData)
variable (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
variable (hc : ∀ (V : S.affineOpens) (f : Γ(S, V)),
  (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
    (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
variable (x₀ : X ⟶ I.subscheme)

variable {p : ℕ} [Fact p.Prime]
variable {S' Y : Scheme.{u}} (I' : S'.IdealSheafData)
variable (γ' : ∀ V : S'.affineOpens, DividedPowers (I'.ideal V))
variable (hc' : ∀ (V : S'.affineOpens) (f : Γ(S', V)),
  (γ' V).IsDPMorphism (γ' (S'.affineBasicOpen f))
    (S'.presheaf.map (homOfLE (S'.basicOpen_le f)).op).hom)
variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (s' : S' ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (y₀ : Y ⟶ I'.subscheme) (f : X ⟶ Y)
variable (g : DividedPowerSchemeHom I I' s s') (hf : f ≫ y₀ = x₀ ≫ g.zeroFiberMap)
variable (hpX : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))
variable (hpY : ∀ U : Y.affineOpens, IsNilpotent (p : Γ(Y, U)))
variable (hγ : ∀ (V : S'.affineOpens) (W : S.affineOpens)
  (hVW : W.1 ≤ g.base ⁻¹ᵁ V.1),
  (γ' V).IsDPMorphism (γ W) (g.base.appLE V W hVW).hom)

end CrystallineRingedGeometry
