/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Quasi-splitting hypotheses for groupoid schemes

`GroupoidScheme.IsQuasiSplittingSituation` packages the hypotheses at a point
of the object scheme. The source and target maps are separated and locally
of finite type, and the source map is quasi-finite at the identity arrow
of that point.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- Standing hypotheses for a groupoid scheme at a point: its source and target maps
are separated and locally of finite type, and its source is quasi-finite at the
identity arrow of the point. -/
class IsQuasiSplittingSituation {S : Scheme.{u}} (G : GroupoidScheme S) (u : G.U.left) :
    Prop where
  /-- The source map is separated. -/
  [source_isSeparated : IsSeparated G.s.left]
  /-- The target map is separated. -/
  [target_isSeparated : IsSeparated G.t.left]
  /-- The source map is locally of finite type. -/
  [source_locallyOfFiniteType : LocallyOfFiniteType G.s.left]
  /-- The target map is locally of finite type. -/
  [target_locallyOfFiniteType : LocallyOfFiniteType G.t.left]
  /-- The source map is quasi-finite at the identity arrow of `u`. -/
  source_quasiFiniteAt_identity : G.s.left.QuasiFiniteAt (G.e.left u)

attribute [instance] IsQuasiSplittingSituation.source_isSeparated
  IsQuasiSplittingSituation.target_isSeparated
  IsQuasiSplittingSituation.source_locallyOfFiniteType
  IsQuasiSplittingSituation.target_locallyOfFiniteType

namespace IsQuasiSplittingSituation

end IsQuasiSplittingSituation

end AlgebraicGeometry.GroupoidScheme
