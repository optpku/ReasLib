/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.Basic
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u v w

/- Definition 27.6.1: the vector bundle associated to `ℱ` is the relative spectrum over `S` of
the symmetric algebra of `ℱ`. -/

