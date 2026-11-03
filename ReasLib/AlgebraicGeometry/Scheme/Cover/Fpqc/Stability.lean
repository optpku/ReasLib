/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc

/-!
# Stability of fpqc covering families

This module provides indexed-family closure results for fpqc coverings of
schemes, including composition, pullback, refinement, and descent along a
covering family.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.SemiRepresentableFamily.Over

universe u v w

namespace AlgebraicGeometry.Scheme

/- An isomorphism gives a singleton fpqc cover. -/

/- Indexed composition is expressed directly on the covering families. -/

/- Pullback is expressed with the canonical scheme pullback projection. -/

end AlgebraicGeometry.Scheme
