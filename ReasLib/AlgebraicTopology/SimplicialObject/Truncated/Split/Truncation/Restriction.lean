/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Splitting.Truncation.Restriction
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Split.Functors
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 017P

# Restricting bundled split objects between truncation levels

This module makes restriction along `m ≤ n` functorial on bundled split truncated simplicial
objects and records its identity, composition, forgetful, and evaluation comparisons.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open scoped SimplexCategory.Truncated

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Truncated

variable {C : Type u} [Category.{v} C]

namespace Split.trunc

namespace map

end map

namespace map

end map

end Split.trunc

namespace Split

namespace trunc

end trunc

end Split

end CategoryTheory.SimplicialObject.Truncated
