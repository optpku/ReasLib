/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Stabilizer
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite

/-!
# Splitting hypotheses for groupoid schemes

`stabilizerOver` is the set of points of the stabilizer scheme over a chosen point of
the object scheme. `SplittingHypotheses` requires that the source and target maps are
separated and locally of finite type, that this set is finite, and that the source map
is quasi-finite in the finite-type sense at each corresponding point of the arrow scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The set of stabilizer points of a groupoid scheme mapping to a given object point. -/
def stabilizerOver {S : Scheme.{u}} (G : GroupoidScheme S) (point : G.U.left) :
    Set G.toPreRelation.stabilizer.left.left :=
  G.toPreRelation.stabilizer.hom.left ⁻¹' ({point} : Set G.U.left)

/-- The source and target maps of a pointed groupoid scheme are separated and locally of
finite type, its stabilizer fibre is finite, and the source map is quasi-finite in the
finite-type sense at the arrow-image of every point of that fibre. -/
def SplittingHypotheses {S : Scheme.{u}} (G : GroupoidScheme S) (point : G.U.left) : Prop :=
  IsSeparated G.s.left ∧ IsSeparated G.t.left ∧
    LocallyOfFiniteType G.s.left ∧ LocallyOfFiniteType G.t.left ∧
      (stabilizerOver G point).Finite ∧
        ∀ g ∈ stabilizerOver G point,
          Scheme.Hom.FiniteType.QuasiFiniteAt G.s.left
            (G.toPreRelation.stabilizerToArrows.left g)

end AlgebraicGeometry.GroupoidScheme
