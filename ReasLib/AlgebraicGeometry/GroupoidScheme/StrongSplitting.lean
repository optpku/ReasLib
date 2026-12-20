/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.StrongSplitting

/-!
# Strong splitting hypotheses for groupoid schemes

`loopPoints` is the set of arrow points whose source and target both equal a chosen
object point. `StrongSplitting` specializes the strong splitting condition for a pair
of scheme morphisms to the source and target maps. It asks that both maps be separated
and locally of finite type, that the loop-point set be finite, and that the source map
be quasi-finite in the finite-type sense at every loop point.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The arrow points of a groupoid scheme whose source and target are a given object point. -/
def loopPoints {S : Scheme.{u}} (G : GroupoidScheme S) (point : G.U.left) : Set G.R.left :=
  Scheme.Hom.commonFiberPoints G.s.left G.t.left point

/-- A pointed groupoid scheme satisfies strong-splitting hypotheses when its source and target
are separated and locally of finite type, its loop-point set is finite, and its source is
finite-type quasi-finite at every loop point. -/
abbrev StrongSplitting {S : Scheme.{u}} (G : GroupoidScheme S) (point : G.U.left) : Prop :=
  Scheme.Hom.StrongSplittingAt G.s.left G.t.left point

namespace StrongSplitting

/-- Separated, locally finite type source and target maps, a finite loop-point set, and source
finite-type quasi-finiteness at its members give strong-splitting hypotheses. -/
theorem of {S : Scheme.{u}} (G : GroupoidScheme S) (point : G.U.left)
    [IsSeparated G.s.left] [IsSeparated G.t.left]
    [LocallyOfFiniteType G.s.left] [LocallyOfFiniteType G.t.left]
    (hfin : (loopPoints G point).Finite)
    (hqf : ∀ arrow ∈ loopPoints G point, Scheme.Hom.FiniteType.QuasiFiniteAt G.s.left arrow) :
    StrongSplitting G point :=
  Scheme.Hom.StrongSplittingAt.of G.s.left G.t.left point hfin hqf

end StrongSplitting

end AlgebraicGeometry.GroupoidScheme
