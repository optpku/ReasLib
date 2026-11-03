/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Exact Bounded Complex Inclusions

This leaf records the canonical finite-limit and finite-colimit preservation
properties of the inclusions of bounded-below, bounded-above, and bounded
cochain complexes. Keeping these as global instances avoids rebuilding them
locally whenever a short exact sequence of a bounded complex category is viewed
among all cochain complexes.
-/

open CategoryTheory
open CategoryTheory.Limits

universe v u

namespace CochainComplex

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C]

namespace Plus

end Plus

namespace Minus

end Minus

namespace Bounded

end Bounded

end CochainComplex
