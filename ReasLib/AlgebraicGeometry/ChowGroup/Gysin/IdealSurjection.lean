/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ZeroScheme
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.VirtualNormalBundle.IdealSurjection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback

/-!
# Gysin homomorphisms from ideal-sheaf quotients

A locally principal closed subscheme equipped with an invertible module and a quotient of its
pulled-back ideal sheaf carries an explicit degree-lowering Gysin homomorphism.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Function Set Topology
open Scheme.Hom.VirtualNormalBundle

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- The scheme-theoretic intersection of a closed subscheme with the reduced closure of a
point. -/
noncomputable def pointIntersection {X : Scheme.{u}} (D : X.IdealSheafData) (x : X) :
    X.IdealSheafData :=
  D ⊔ (Scheme.PointClosure.reducedStructure x).ideal

/-- The canonical closed immersion from the point intersection to `D`. -/
@[reducible]
noncomputable def pointIntersectionToSubscheme {X : Scheme.{u}}
    (D : X.IdealSheafData) (x : X) : (D.pointIntersection x).subscheme ⟶ D.subscheme :=
  inclusion le_sup_left

end AlgebraicGeometry.Scheme.IdealSheafData
