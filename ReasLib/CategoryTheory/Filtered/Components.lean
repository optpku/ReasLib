/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Filtered.ParallelPairCocones
public import ReasLib.CategoryTheory.Filtered.SpanCocones

/-!
# Filtered connected components

Span cocones supply common successors inside a connected component, while parallel-pair cocones
supply the remaining filteredness axiom.  This module packages that recurring passage once.
-/

@[expose] public section

universe u v

namespace CategoryTheory

variable {I : Type u} [Category.{v} I]

namespace ConnectedComponents

namespace component

end component

end ConnectedComponents

end CategoryTheory
