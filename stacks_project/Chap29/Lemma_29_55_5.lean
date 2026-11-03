/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism.RelativeNormalization
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 29.55.5: for a quasi-compact, quasi-separated, dominant morphism of schemes, the
categories of factorizations whose second map is respectively a universal homeomorphism or a
universal homeomorphism inducing residue-field isomorphisms have initial objects. Both initial
factorizations commute with restriction to open subschemes of the target. -/

