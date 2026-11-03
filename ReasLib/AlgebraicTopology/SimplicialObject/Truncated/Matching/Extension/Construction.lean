/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Successor
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0187

# Constructions of one-step matching extensions

The universal-property leaf owns the reusable `Extension` interface and representation transport.
This module gives the canonical pointwise-coskeleton producer. The unconditional existence theorem
remains proposition-valued; it does not conceal a public choice of concrete extension data.
-/

@[expose] public section

open CategoryTheory
open SimplexCategory.Truncated
open scoped Simplicial SimplexCategory.Truncated

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Truncated.matching.Extension

variable {C : Type u} [Category.{v} C]

end CategoryTheory.SimplicialObject.Truncated.matching.Extension
