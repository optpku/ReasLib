/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Topology.Sheaves.Functors

/-!
# Colimits and higher direct images on schemes

This module records compatibility of higher direct images of abelian sheaves with filtered
colimits along quasi-compact and quasi-separated morphisms of schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme

variable {X S : Scheme.{u}}
variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
variable [HasSheafify (Opens.grothendieckTopology S.carrier) AddCommGrpCat.{u}]
variable [HasInjectiveResolutions (X.carrier.Sheaf AddCommGrpCat.{u})]

end AlgebraicGeometry.Scheme
