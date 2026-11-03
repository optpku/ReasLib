/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Splitting.Monic
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Splitting.OfIso
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Splitting.Map
public import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.Tactic.CrossRefAttribute

/-!
# Transport of monic truncated splittings

This module transports monicity and splitness along isomorphisms and functors. Ordinary proof
terms form the reusable API; instances are thin wrappers for typeclass search.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u v₂ u₂

namespace CategoryTheory.SimplicialObject.Truncated

variable {C : Type u} [Category.{v} C]

namespace Splitting

variable {n : ℕ} {X : SimplicialObject.Truncated C n} 

namespace IsMonic

end IsMonic

namespace ofIso

end ofIso

namespace map

end map

end Splitting

namespace IsSplit

end IsSplit

end CategoryTheory.SimplicialObject.Truncated
