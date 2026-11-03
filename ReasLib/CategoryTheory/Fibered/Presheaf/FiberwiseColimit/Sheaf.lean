/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Presheaf.FiberwiseColimit.Adjunction
public import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sheafified fiberwise colimits

This leaf sheafifies the topology-independent fiberwise-colimit presheaf.  The source topology is
arbitrary: only the underlying source presheaf and the target sheafification are used.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v wX vX a b

namespace CategoryTheory.FiberedCategoryOver.Presheaf.fiberwiseColimit

variable {C : Type u} [Category.{v} C]
variable (X : FiberedCategoryOver.{u, v, wX, vX} C)
variable (A : Type a) [Category.{b} A]
variable (K : GrothendieckTopology X.total) (J : GrothendieckTopology C)
variable [∀ V : C, HasColimitsOfShape (X.p.Fiber V)ᵒᵖ A]
variable [HasWeakSheafify J A]

end CategoryTheory.FiberedCategoryOver.Presheaf.fiberwiseColimit
