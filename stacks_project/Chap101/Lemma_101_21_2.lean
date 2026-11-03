/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.LocallyQuasiFinite
import StacksCheckRecall

/-!
# Shrinking a locally finite-type presentation to a locally quasi-finite morphism

A locally finite-type morphism from an algebraic space to an algebraic stack
becomes locally quasi-finite after shrinking the source around the image of a
zero-dimensional point of a cartesian field fibre.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 101.21.2: Let `X` be an algebraic stack. Consider a cartesian diagram
where `U` is an algebraic space, `k` is a field, and `U ⟶ X` is locally of
finite type. Let `z` be a point of an algebraic-space model `F` of the
cartesian field fibre `U ×_X Spec(k)` with `dimensionAt z = 0`. Then after
replacing `U` by an open subspace containing the image of `z` in `|U|`, the
morphism `U ⟶ X` is locally quasi-finite. -/

end AlgebraicGeometry.AlgebraicStack
