/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.SmallBoundClosed.Operations
import StacksCheckRecall

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme
open scoped Cardinal AlgebraicGeometry

/- Lemma 3.9.9. Small bound-closed full subcategories of schemes have fibre products
and countable coproducts preserved by inclusion, and contain representatives of the
subschemes, bounded open gluings, and affine-ring constructions checked below. -/

