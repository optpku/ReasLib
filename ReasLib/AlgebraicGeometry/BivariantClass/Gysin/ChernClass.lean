/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Codimension.Cap
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.ChernCharacter.Cap
public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Codimension
public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Commutation
public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Fundamental
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Canonical
public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

open Scheme.Hom Scheme.Hom.VirtualNormalBundle

end AlgebraicGeometry.BivariantClass
