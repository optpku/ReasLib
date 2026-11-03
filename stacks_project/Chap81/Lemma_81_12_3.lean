/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.BeauvilleLaszlo.AffineMorphismProperties
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.BeauvilleLaszloGlueing

universe u

/- Lemma 81.12.3
For a Beauville–Laszlo glueing pair, the canonical equivalence on affine glueable
algebraic spaces identifies the six morphism properties with the same properties
on all three components of the corresponding affine triples.
-/

