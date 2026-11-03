/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Valuation
import StacksCheckRecall

/-!
# Lemma 29.6.5

Valuative realization of points of a quasi-compact scheme-theoretic image.

@stack 02JQ
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 29.6.5: a point of the scheme-theoretic image of a quasi-compact morphism
admits a valuative realization whose generic point lifts to the source. -/

/- Consequently, every point of the scheme-theoretic image is a specialization of an
actual image point. -/

