/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PhPrecoverage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenSite

/-!
# Localized ph topologies of algebraic spaces

The ph Grothendieck topology induces a topology on the category of algebraic
spaces over an algebraic space. Localizing any chosen big ph site gives the
same topology.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A big ph site of algebraic spaces over `S` is a chosen big site for the ph
covering class. -/
abbrev ChosenBigPhSite (S : Scheme.{u}) :=
  ChosenBigSite (phPrecoverage : Precoverage (AlgebraicSpace S))

/-- The Grothendieck topology on `Over X` induced by the ph topology on
algebraic spaces over `S`. -/
abbrev overPhTopology {S : Scheme.{u}} (X : AlgebraicSpace S) :
    GrothendieckTopology (Over X) :=
  (phPrecoverage : Precoverage (AlgebraicSpace S)).toGrothendieck.over X

end AlgebraicGeometry.AlgebraicSpace
