/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GaloisPullback.ResidualGerbe
import StacksCheckRecall

/-!
# A one-point non-Noetherian algebraic space

The quotient of the algebraic-closure pullback by the discrete absolute Galois
group is reduced and has one point. Its canonical field-valued point is a
locally finite type monomorphism and its residual gerbe, but is not an isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.AlgebraicSpace.GaloisPullback
open AlgebraicGeometry.Scheme.PreRelation
open FiberedCategoryOver
open FiberedCategoryOver.Groupoids (toFunctor )
open scoped Bicategory

/- Example 100.11.6: the canonical field-spectrum point of the Galois pullback
quotient is not an isomorphism. -/

#check (base_eq : base = Spec (CommRingCat.of AlgebraicNumbers.algebraicQ))
#check (cover_left : cover.left = pullback specMapQ specMapQ)
#check (cover_hom : cover.hom = pullback.snd specMapQ specMapQ)

