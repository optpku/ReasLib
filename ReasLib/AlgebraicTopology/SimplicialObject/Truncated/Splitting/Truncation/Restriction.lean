/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Splitting.Monic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Restricting chosen splittings between truncation levels

This module restricts a chosen `n`-truncated splitting along a comparison `m ≤ n` and records
its identity, composition, monicity, and splitness API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open scoped SimplexCategory.Truncated

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Truncated

variable {C : Type u} [Category.{v} C]

namespace Splitting

namespace trunc

end trunc

namespace IsMonic

end IsMonic

namespace trunc

end trunc

end Splitting

namespace IsSplit

end IsSplit

end CategoryTheory.SimplicialObject.Truncated
