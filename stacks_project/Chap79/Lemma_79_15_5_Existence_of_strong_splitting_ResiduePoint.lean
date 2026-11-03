/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.ResiduePoint

/-! # Residue-field points of the finite-part localization -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

#check (AlgebraicGeometry.GroupoidScheme.residueMap :
  ∀ {S : Scheme.{u}} (G : GroupoidScheme S) (u : G.U.left),
    ofOver (GroupoidScheme.residueOver G u) ⟶ ofOver G.U)

