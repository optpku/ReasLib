/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.QuasiAffine.Ample
import StacksCheckRecall

/-!
# Lemma 71.14.7

A morphism of algebraic spaces is quasi-affine if and only if its
structure sheaf is relatively ample.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicSpace CategoryTheory

universe u

/- Lemma 71.14.7: let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of algebraic
spaces over `S`. Then `f` is quasi-affine if and only if `𝒪_X` is `f`-relatively
ample. -/

