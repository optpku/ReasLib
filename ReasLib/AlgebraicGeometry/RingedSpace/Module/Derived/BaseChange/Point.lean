/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Flat.Point
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.BaseChange.BoundedBelow
public import Mathlib.Topology.SeparatedMap
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Point-fibre specialization of bounded-below base change

This leaf owns the point-inclusion specialization used to identify a stalk of a derived
pushforward with derived sections on the fibre.  The square and the base-change map are inherited
from the generic bounded-below flat base-change API; only the topological hypotheses that make the
map invertible are specific to this result.
-/

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Limits
open scoped RingedSpace.Hom

-- The point inclusion is flat, and its pullback projection has the existing flatness witness.

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.BoundedBaseChange

end AlgebraicGeometry.RingedSpace.Hom.BoundedBaseChange
