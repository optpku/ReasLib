/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Splitting.Truncation.FromSimplicial
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Split.Functors
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Split.Truncation.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 017P

# Truncating bundled split simplicial objects

This module makes finite truncation functorial on bundled split simplicial objects and compares
direct truncation with truncation through an intermediate level.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open scoped SimplexCategory.Truncated

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

namespace Split.truncation

namespace map

end map

namespace map

end map

end Split.truncation

namespace Split

namespace truncation

end truncation

end Split

end CategoryTheory.SimplicialObject
