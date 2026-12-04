/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.RingedMorphism
public import ReasLib.AlgebraicGeometry.RingedSite.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module

/-!
# Relative data for evaluating crystalline pushforwards

The evaluation setup includes a morphism between prime-local divided-power
bases and a map of their source schemes that commutes with the induced map on
closed fibres. A test divided-power scheme comes with a structure map to the
source base. The module brings this data together with localization of ringed
sites and module functors for ringed topoi.
-/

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
