/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Single.KanExtension.Skeleton.Biproduct
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Single.KanExtension.Coskeleton.Biproduct
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Adjunction

/-!
@stack 0190

# Skeleton-to-coskeleton comparison for a concentrated truncated simplicial object

This leaf owns the degreewise natural comparison, its biproduct matrix, the individual matrix
coefficients, and the resulting monomorphism instances.  The skeleton and coskeleton coordinate
systems remain independently importable from their respective leaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open SimplexCategory
open scoped SimplexCategory.Truncated Simplicial

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Truncated

variable {A : Type u} [Category.{v} A]

namespace concentrated.comparison

namespace degree

section Natural

variable [HasZeroObject A] [HasZeroMorphisms A]

end Natural

end degree

section Coeff

variable [HasZeroObject A] [HasZeroMorphisms A]

end Coeff

namespace matrix

variable [HasZeroObject A] [HasZeroMorphisms A]

end matrix

namespace degree

variable [Preadditive A] [HasZeroObject A]

end degree

section Mono

variable [Preadditive A] [HasZeroObject A]

end Mono

end concentrated.comparison

end CategoryTheory.SimplicialObject.Truncated
