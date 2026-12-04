/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.StructureSheaf
public import ReasLib.AlgebraicGeometry.Crystalline.Module

/-!
# Crystalline module imports for restriction to thickenings

This module collects the crystalline structure sheaf and module sheaf
imports. The module data assign a sheaf of modules on each thickening and
give a map from the pullback of the target module to the source module
along each morphism of thickenings.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Crystalline

noncomputable section

universe u

namespace CrystallineModuleSheaf

variable {S : Scheme.{u}} {I : S.IdealSheafData}
  {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
  {h_compatible : ∀ (V : S.affineOpens) (f : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
      (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
  {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}

end CrystallineModuleSheaf
