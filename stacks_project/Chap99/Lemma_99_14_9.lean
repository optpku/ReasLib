/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Polarized.Pushout
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.Functor

universe u

/- Lemma 99.14.9. Restriction of polarized families across a pushout square of
schemes is an equivalence when the top horizontal morphism is a thickening and
the left vertical morphism is affine. -/

