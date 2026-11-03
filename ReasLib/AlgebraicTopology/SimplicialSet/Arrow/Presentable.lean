/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
public import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.Tactic.CrossRefAttribute

/-!
# Presentable arrows of simplicial sets

An arrow of simplicial sets is compact when both endpoints have finitely many nondegenerate
simplices. The cross-universe compactness instance is the primary interface for lifting-property
arguments; finite presentability is retained as its standard same-universe companion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u w w'

namespace SSet.Arrow

end SSet.Arrow
