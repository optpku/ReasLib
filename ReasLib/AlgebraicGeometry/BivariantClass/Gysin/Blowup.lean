/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.ExcessConormal
public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.BaseChange
public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Flat

/-!
# Gysin formula for blowups

Restriction of a blowup Gysin class is the top Chern class of the dual excess
conormal kernel composed with flat pullback along the exceptional projection.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.IsBlowup

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

open Scheme.Hom.VirtualNormalBundle

end AlgebraicGeometry.BivariantClass
