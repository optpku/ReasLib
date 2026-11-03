/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Section
import StacksCheckRecall

/-!
# Lemma 29.6.8

The scheme-theoretic image of a section of a separated morphism agrees with the target over
the retrocompact open on which the section is defined.

@stack 0CNG
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 29.6.8: for a section over a retrocompact open of a separated morphism, the
scheme-theoretic image maps isomorphically to the target over that open. -/

