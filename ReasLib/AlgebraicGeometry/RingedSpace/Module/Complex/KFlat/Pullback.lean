/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.KFlat.EnoughPoints
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite
public import Mathlib.Topology.Sheaves.Points
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of K-flat complexes on ringed spaces

The opens-site presentation has enough points, so the generic ringed-site pullback criterion gives
the ringed-space statement without exposing stalk comparisons or auxiliary monoidal instances.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape
open scoped RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.CochainComplex.IsKFlat

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.CochainComplex.IsKFlat

end
