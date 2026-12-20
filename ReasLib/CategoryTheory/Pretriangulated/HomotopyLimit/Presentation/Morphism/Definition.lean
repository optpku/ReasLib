/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Presentation.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Definition of Morphisms of Homotopy-Limit Presentations

The data owner for a compatible map of explicit Milnor presentations over a morphism of
sequential inverse systems, together with equality and reindexing along equality of tower maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

noncomputable section

universe u v

namespace CategoryTheory.HomotopyLimit

open SequentialInverseSystem.Milnor

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A morphism between homotopy-limit presentations over a morphism of sequential inverse
systems. It records the map of presented objects and the two squares needed for the associated
morphism of Milnor triangles. -/
@[stacks 08TC "morphism of homotopy-limit presentations"]
structure Presentation.Hom {K L : SequentialInverseSystem D} (α : K ⟶ L)
    {X Y : D} (P : Presentation K X) (Q : Presentation L Y) where
  /-- The map between the presented homotopy-limit objects. -/
  hom : X ⟶ Y
  /-- Compatibility with the inclusions into the explicitly retained product cones. -/
  ιComm : CommSq P.ι hom (ProductCone.map P.product Q.product α) Q.ι
  /-- Compatibility with the connecting maps and the shifted map of presented objects. -/
  connectingComm :
    CommSq P.connecting (ProductCone.map P.product Q.product α)
      (hom⟦(1 : ℤ)⟧') Q.connecting

namespace Presentation.Hom

/-- Reindex a morphism of homotopy-limit presentations along an equality of the underlying
tower morphisms. -/
def rebase {K L : SequentialInverseSystem D} {α β : K ⟶ L} {X Y : D}
    {P : Presentation K X} {Q : Presentation L Y}
    (h : α = β) (φ : Hom α P Q) : Hom β P Q :=
  h ▸ φ

end Presentation.Hom

end CategoryTheory.HomotopyLimit
