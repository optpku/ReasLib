/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeTheoreticImage.Valuation
import StacksCheckRecall

/-!
# Valuative realization of points of scheme-theoretic images

A point of the scheme-theoretic image of a quasi-compact morphism of algebraic
spaces is realized by a valuation ring whose generic point lifts to the source.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

open AlgebraicSpace

/- Lemma 67.16.5: Every point of the scheme-theoretic image of a quasi-compact
morphism of algebraic spaces admits a valuative realization whose generic point
lifts to the source. -/

