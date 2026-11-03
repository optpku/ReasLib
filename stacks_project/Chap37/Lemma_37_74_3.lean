/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversallyOpen.Affine
import StacksCheckRecall

@[expose] public section

open scoped BigOperators

universe u

/- Lemma 37.74.3: if `b : Fin d → B` generates the `A`-module `B`, then
`Spec B ⟶ Spec A` is universally open exactly when the image of the basic open defined by
the linear form `∑ i, X i * C (b i)` is open in `Spec (MvPolynomial (Fin d) A)`. -/

