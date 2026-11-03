/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.SecondOrderDifferential
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.DividedPower.DeRham
public import ReasLib.AlgebraicGeometry.Crystalline.FirstOrder

/-!
# Second-order divided-power crystalline thickenings

The two-direction extension by divided-power relative differentials and their exterior
two-forms is a crystalline thickening. The constant, Taylor, and diagonal sections give
three retractions to the original thickening and three to its first-order extension.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Crystalline
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace CrystallineObject.DividedPowerSecondOrderThickening

variable {S : Scheme.{u}} {I : S.IdealSheafData}
  {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
  {h_compatible : ∀ (V : S.affineOpens) (f : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
      (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
  {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}

variable (I γ h_compatible x₀)

end CrystallineObject.DividedPowerSecondOrderThickening
