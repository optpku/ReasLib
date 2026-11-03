/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Presheaf.FiberwiseColimit.Sheaf
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Projection
public import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fiberwise colimits and lower shriek

For the inherited topology of a fibered projection, its lower shriek is computed by sheafifying
the topology-independent fiberwise-colimit presheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v wX vX a b

namespace CategoryTheory.FiberedCategoryOver.Presheaf.fiberwiseColimit

variable {C : Type u} [Category.{v} C]
variable (X : FiberedCategoryOver.{u, v, wX, vX} C)
variable (A : Type a) [Category.{b} A]
variable (J : GrothendieckTopology C)
variable [∀ V : C, HasColimitsOfShape (X.p.Fiber V)ᵒᵖ A]
variable [HasWeakSheafify J A]

end CategoryTheory.FiberedCategoryOver.Presheaf.fiberwiseColimit
