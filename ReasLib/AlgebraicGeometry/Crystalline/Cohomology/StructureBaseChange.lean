/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.RingedMorphism.StructureComparison
public import ReasLib.AlgebraicGeometry.Crystalline.Cohomology.OrdinaryBaseChange
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.BaseChange.Ordinary
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.CompositionIso
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Thickening.Comparison

/-!
# Structure comparisons and base change in crystalline cohomology

This module reexports crystalline structure comparisons based on factoring
scheme maps through open subschemes. It also exports the ordinary base change
and derived module pullback interfaces, together with the transport of
inverse-image modules along commutative squares of ringed-topos thickenings.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option maxHeartbeats 2000000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Crystalline CrystallineCoefficients

noncomputable section

universe u

namespace CrystallineRingedGeometry

variable {S X : Scheme.{u}} (I : S.IdealSheafData)
  (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
  (hc : ∀ (V : S.affineOpens) (a : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen a))
      (S.presheaf.map (homOfLE (S.basicOpen_le a)).op).hom)
  (x₀ : X ⟶ I.subscheme)

variable {p : ℕ} [Fact p.Prime]
variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (hpX : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))

variable {S' X' : Scheme.{u}} (I' : S'.IdealSheafData)
  (γ' : ∀ V : S'.affineOpens, DividedPowers (I'.ideal V))
  (hc' : ∀ (V : S'.affineOpens) (a : Γ(S', V)),
    (γ' V).IsDPMorphism (γ' (S'.affineBasicOpen a))
      (S'.presheaf.map (homOfLE (S'.basicOpen_le a)).op).hom)
  (s' : S' ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
  (x'₀ : X' ⟶ I'.subscheme) (f : X ⟶ X')
  (g : DividedPowerSchemeHom I I' s s') (hf : f ≫ x'₀ = x₀ ≫ g.zeroFiberMap)
  (hpX' : ∀ U : X'.affineOpens, IsNilpotent (p : Γ(X', U)))
  (hγ : ∀ (V : S'.affineOpens) (W : S.affineOpens) (hVW : W.1 ≤ g.base ⁻¹ᵁ V.1),
    (γ' V).IsDPMorphism (γ W) (g.base.appLE V W hVW).hom)

end CrystallineRingedGeometry
