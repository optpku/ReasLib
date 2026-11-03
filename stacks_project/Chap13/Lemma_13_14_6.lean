/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Triangulated
import StacksCheckRecall

@[expose] public section

/-!
# Derived Functors and Distinguished Triangles

The reusable statement and its pointwise-value triangle live in the model-independent
`ReasLib.CategoryTheory.Functor.Derived` hierarchy.  This chapter file records the source-facing
clauses without retaining a second implementation of denominator-triangle infrastructure.
-/

open CategoryTheory

/-
Lemma 13.14.6 (05SC): for an exact functor of triangulated categories and a saturated
multiplicative system compatible with triangulation, source-definedness of `RF` at any two
vertices of a distinguished triangle implies source-definedness at the third, and the canonical
triangle of derived values is distinguished.  The same statements hold for `LF`.
-/

