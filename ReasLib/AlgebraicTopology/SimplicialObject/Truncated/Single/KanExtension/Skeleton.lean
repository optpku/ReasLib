/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Single.Object
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
public import ReasLib.AlgebraicTopology.SimplexCategory.EpiMono
public import ReasLib.CategoryTheory.Functor.LeftKanExtension.ColimitMap

/-!
# Skeleton of a truncated simplicial object concentrated in one degree

This leaf owns the pointwise skeleton coordinates of `Truncated.concentrated B k`, their
structure-map formulas, and their natural assembly in the coefficient object.  It is independent
of biproduct decompositions and category-wide finite-colimit instances.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open SimplexCategory
open scoped SimplexCategory.Truncated Simplicial

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Truncated

variable {A : Type u} [Category.{v} A]

namespace concentrated.skeleton

variable [HasZeroObject A] [HasZeroMorphisms A]

namespace Internal

/-- The costructured arrow represented by an epimorphism `[n] ⟶ [k]`. -/
abbrev topArrow {k n : ℕ} (f : EpiHom ⦋n⦌ ⦋k⦌) :
    CostructuredArrow (SimplexCategory.Truncated.inclusion k).op (op ⦋n⦌) :=
  CostructuredArrow.mk (Y := op (top k)) f.hom.op

end Internal

namespace degree

end degree

end concentrated.skeleton

end CategoryTheory.SimplicialObject.Truncated
