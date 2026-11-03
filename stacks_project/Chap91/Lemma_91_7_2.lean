/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Ext
public import Mathlib.Topology.Sheaves.Sheaf
import StacksCheckRecall

/-!
# Representing Ext¹ of the naive cotangent complex by a conormal map

On a topological space, after a locally surjective polynomial presentation, any class in
`Ext⁽1⁾` of the naive cotangent complex is the class of an actual map out of the conormal source.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf TopologicalSpace
open SheafOfModules.RingedSite
open scoped DerivedExt

noncomputable section

universe u

namespace TopCat.Sheaf.NaiveCotangent

open SheafOfModules.RingedSite.NaiveCotangent

variable {X : TopCat.{u}}
variable [(Opens.grothendieckTopology X).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable {A : CategoryTheory.Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
variable {B : Under A}
variable (G : SheafOfModules (ringSheaf (Opens.grothendieckTopology X) B.right))
variable [derivedCategory :
  HasDerivedCategory (SheafOfModules (ringSheaf (Opens.grothendieckTopology X) B.right))]

/- Lemma 91.7.2: every derived extension class of the naive cotangent complex is represented,
after a locally surjective polynomial presentation, by a map from the conormal source. -/

end TopCat.Sheaf.NaiveCotangent
