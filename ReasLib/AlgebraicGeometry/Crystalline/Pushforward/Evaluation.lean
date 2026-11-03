/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.RingedMorphism
public import ReasLib.AlgebraicGeometry.RingedSite.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Crystalline.Evaluation

variable {p : ℕ} [Fact p.Prime] (B B' : Base.{u} p)

variable (g : DividedPowerScheme.Hom B.dividedPowerScheme B'.dividedPowerScheme)
  (f : B.source ⟶ B'.source)
  (hf : f ≫ B'.sourceToClosed = B.sourceToClosed ≫ g.zeroFiberMap)
   (T : DividedPowerScheme.{u})
  
  (πT : DividedPowerScheme.Hom T B.dividedPowerScheme)

end AlgebraicGeometry.Scheme.Crystalline.Evaluation
