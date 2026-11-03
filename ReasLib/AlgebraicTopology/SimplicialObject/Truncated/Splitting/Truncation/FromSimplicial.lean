/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Splitting
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Splitting.Monic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Truncating chosen splittings of simplicial objects

This module restricts a chosen splitting of a simplicial object to a finite truncation and
records the induced splitness and monicity API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open scoped SimplexCategory.Truncated

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C] {X : SimplicialObject C}

namespace Splitting

namespace truncation

end truncation

namespace IsMonic

end IsMonic

namespace truncation

end truncation

end Splitting

namespace IsSplit

end IsSplit

end CategoryTheory.SimplicialObject
