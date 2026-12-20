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
public import ReasLib.CategoryTheory.Functor.RightKanExtension.LimitMap

/-!
# Coskeleton of a truncated simplicial object concentrated in one degree

This leaf owns the pointwise coskeleton coordinates of `Truncated.concentrated B k`, their
structure-map formulas, and their natural assembly in the coefficient object.  It is independent
of biproduct decompositions and category-wide finite-limit instances.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open SimplexCategory
open scoped SimplexCategory.Truncated Simplicial

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Truncated

variable {A : Type u} [Category.{v} A]

namespace concentrated.coskeleton

variable [HasZeroObject A] [HasZeroMorphisms A]

namespace Internal

/-- The structured arrow represented by a monomorphism `[k] ⟶ [n]`. -/
abbrev topArrow {k n : ℕ} (f : MonoHom ⦋k⦌ ⦋n⦌) :
    StructuredArrow (op ⦋n⦌) (SimplexCategory.Truncated.inclusion k).op :=
  StructuredArrow.mk (Y := op (top k)) f.hom.op

end Internal

namespace degree

end degree

end concentrated.coskeleton

end CategoryTheory.SimplicialObject.Truncated
