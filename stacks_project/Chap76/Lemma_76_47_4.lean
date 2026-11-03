/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Perfect.Flat
import StacksCheckRecall

/-!
# Flat perfect morphisms of algebraic spaces

A morphism of algebraic spaces is flat and perfect if and only if it is flat
and locally of finite presentation.
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 76.47.4: A morphism of algebraic spaces over a scheme is flat and
perfect if and only if it is flat and locally of finite presentation. -/

