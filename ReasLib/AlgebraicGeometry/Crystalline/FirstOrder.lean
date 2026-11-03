/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Differentials
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.DividedPower.Canonical
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.SquareZeroExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TrivSqZeroExt
public import ReasLib.RingTheory.DividedPowers.FirstOrder

/-!
# The divided-power first-order crystalline thickening

The square-zero extension by canonical divided-power relative differentials has two
distinguished sections: the constant section and the universal Taylor section. Its full
coordinate ideal carries the coordinate divided powers.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Crystalline
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace CrystallineObject.DividedPowerFirstOrderThickening

variable {S : Scheme.{u}} {I : S.IdealSheafData}
  {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
  {h_compatible : ∀ (V : S.affineOpens) (f : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
      (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
  {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}

variable (I γ h_compatible x₀)

variable {I γ h_compatible x₀}

end CrystallineObject.DividedPowerFirstOrderThickening
