/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Fibered.Presheaf
public import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fiberwise colimits of presheaves

This leaf owns the topology-independent presheaf obtained by taking a colimit over each fiber of a
fibered category.  Sheafification and lower-shriek identifications belong to higher layers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v wX vX a b

namespace CategoryTheory.FiberedCategoryOver.Presheaf

variable {C : Type u} [Category.{v} C]
variable (X : FiberedCategoryOver.{u, v, wX, vX} C)
variable (A : Type a) [Category.{b} A]

/-- The colimit of the restriction of a presheaf to the fiber over `V`. -/
@[stacks 08PI "fiberwise colimit object"]
noncomputable def fiberwiseColimitObj
    (F : X.totalᵒᵖ ⥤ A) (V : Cᵒᵖ)
    [HasColimitsOfShape (X.p.Fiber V.unop)ᵒᵖ A] : A :=
  colimit (restrict X A F V.unop)

namespace fiberwiseColimit

/-- The map on one fiberwise colimit induced by a morphism of total presheaves. -/
@[stacks 08PI "fiberwise colimit coefficient map component"]
noncomputable def mapApp
    {F G : X.totalᵒᵖ ⥤ A} (τ : F ⟶ G) (V : Cᵒᵖ)
    [HasColimitsOfShape (X.p.Fiber V.unop)ᵒᵖ A] :
    fiberwiseColimitObj X A F V ⟶ fiberwiseColimitObj X A G V :=
  colimMap (restrictMap X A τ V.unop)

end fiberwiseColimit

end CategoryTheory.FiberedCategoryOver.Presheaf
