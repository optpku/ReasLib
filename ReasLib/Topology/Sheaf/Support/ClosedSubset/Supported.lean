/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Sheaves.SheafCondition.PairwiseIntersections
public import ReasLib.Topology.Sheaf.Subset.General
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Kernel

/-!
# Restricting an ambient sheaf supported on a closed subset

An ambient support object can be recovered from its restriction to the closed subspace.
On an open of the subspace, the restriction is modeled by sections on its largest ambient
open. Extension to that open glues the original section with zero on the open complement.
The gluing maps come from the ambient sheaf condition, including for an empty cover.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite

noncomputable section

universe w u

namespace TopCat.Sheaf.ClosedSubset.SectionsWithSupport

variable {X : TopCat.{w}} {Z : Set X}
variable {C : Type u} [Category.{w} C]
variable {FC : C → C → Type w} {CC : C → Type w}
variable [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{w} C FC]
variable [IsAlgebraicStructure C (CategoryTheory.forget C)]
variable [HasColimits C] [HasZeroMorphisms C]

/-- Factor a morphism vanishing on the open complement through the ambient support object. -/
def liftToObject (hZ : IsClosed Z) {G F : X.Sheaf C} (f : G ⟶ F)
    (hf : f ≫ restrictionToComplement hZ F = 0) : G ⟶ object hZ F :=
  kernel.lift _ f hf ≫
    (PreservesKernel.iso ((evaluation (X.Sheaf C) (X.Sheaf C)).obj F)
      (Sheaf.pullbackPushforwardAdjunction C (openComplementInclusion hZ)).unit).inv

end TopCat.Sheaf.ClosedSubset.SectionsWithSupport

end
