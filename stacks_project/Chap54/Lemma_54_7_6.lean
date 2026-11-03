/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification.Cohomology

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 54.7.6: in Situation 54.7.1, if `X` is normal and `A` is Nagata, then
the morphisms in `D(A)` from the residue field shifted by `-1` to `Rf_*𝒪_X` form a
subsingleton. Here `Rf_*𝒪_X` is viewed in `D(A)` using derived affine global sections. -/

