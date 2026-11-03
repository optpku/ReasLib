/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Ext.FiniteTotalDimension
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.Bounded
open scoped DerivedExt DerivedCategory.CohomologyIn

universe u

/- Lemma 57.5.3: for a proper scheme over a field, a bounded coherent complex `K`
and a perfect derived module `E`, the graded family of derived Ext modules has
finite total dimension over the field. -/

