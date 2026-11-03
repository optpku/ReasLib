/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import ReasLib.Topology.Sheaf.Subset.General
public import ReasLib.Topology.Sheaf.Support
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sheaves on closed subsets: stalk vanishing and essential image

For a closed subset `Z ⊆ X`, the pushforward of a sheaf on `Z` has trivial stalks at points
not in `Z`. This characterizes the essential image of the closed-subset pushforward functor.

## Main declarations

- `TopCat.Sheaf.ClosedSubset.stalk_isTerminal_of_not_mem`: stalk vanishes outside `Z`
- `TopCat.Sheaf.ClosedSubset.essImage_iff`: essential image characterization
- `TopCat.Sheaf.ClosedSubset.AddCommGrp.stalk_isZero_of_not_mem`: additive version
- `TopCat.Sheaf.ClosedSubset.not_preservesBinaryCoproducts`: a proper closed inclusion gives a
  pushforward that is not cocontinuous
- `TopCat.Sheaf.ClosedSubset.not_rightExact`: that pushforward is not right exact
- `TopCat.Sheaf.ClosedSubset.not_isLeftAdjoint`: that pushforward has no right adjoint
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
open scoped TopCat

noncomputable section

universe v w

namespace TopCat.Sheaf.ClosedSubset

variable {X : TopCat.{v}}

section TypeValued

end TypeValued

section General

variable {C : Type w} [Category.{v} C]
variable {FC : C → C → Type v} {CC : C → Type v}
variable [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{v} C FC]
variable [HasColimits C] [HasLimits C]
variable [PreservesLimits (CategoryTheory.forget C)]
variable [PreservesFilteredColimits (CategoryTheory.forget C)]
variable [(CategoryTheory.forget C).ReflectsIsomorphisms]
variable [HasWeakSheafify (Opens.grothendieckTopology X) C]

section EssentialImage

end EssentialImage

end General

section TypeEssentialImage

end TypeEssentialImage

namespace AddCommGrp

variable {Z : Set X}

end AddCommGrp

section NonExactness

end NonExactness

end TopCat.Sheaf.ClosedSubset

end

end
