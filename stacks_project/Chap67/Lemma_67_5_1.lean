/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
import StacksCheckRecall

/-!
# Representable surjective morphisms of algebraic spaces

A representable morphism of algebraic spaces is surjective in the
sense of Section 67.3 if and only if the induced map of associated
point spaces is surjective.
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 67.5.1: A representable morphism of algebraic spaces has surjective
represented scheme base changes if and only if its induced map on points is
surjective. -/

