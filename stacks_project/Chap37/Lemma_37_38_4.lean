/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Slicing.Separable

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open scoped AlgebraicGeometry

universe u

/- Lemma 37.38.4: a smooth point with separable residue-field extension that
is not generic in its fibre lies on an effective Cartier divisor in an affine
neighbourhood whose morphism to the base is smooth. -/

