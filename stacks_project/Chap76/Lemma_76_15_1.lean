/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.UniversalFirstOrder

/-!
# Checking universal first-order thickenings of algebraic spaces

A first-order thickening of algebraic spaces over `X` is universal if and only
if unique dotted lifts exist against first-order test thickenings whose
enlarged space is a scheme, equivalently an affine scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 76.15.1: a first-order thickening over `X` is universal if and only if
every compatible first-order test thickening whose enlarged space is a scheme
admits a unique lift over `X`. -/

/- The affine-scheme testing criterion of Lemma 76.15.1. -/

/- A first-order thickening `i : Z ⟶ Z'` over `X` is universal if and only if
unique dotted lifts exist against first-order test thickenings represented by
affine schemes over `S`. -/

