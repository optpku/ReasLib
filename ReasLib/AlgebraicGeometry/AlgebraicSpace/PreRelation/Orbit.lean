/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Relation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.Points

/-!
# Point-set orbits of a pre-relation

The `R`-orbit of a point of `|U|` is the equivalence class of that point for the undirected
equivalence closure of the image relation `|R| → |U| × |U|`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

variable {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}

end AlgebraicGeometry.AlgebraicSpace.PreRelation
