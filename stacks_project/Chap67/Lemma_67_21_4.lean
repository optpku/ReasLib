/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.QuasiAffine
import StacksCheckRecall

/-!
# Composition of quasi-affine morphisms of algebraic spaces

The composition of quasi-affine morphisms of algebraic spaces is quasi-affine.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

/- Lemma 67.21.4: The composition of quasi-affine morphisms is quasi-affine. -/

