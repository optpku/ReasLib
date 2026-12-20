/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Fundamental
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.Finiteness
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ClassGroup
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.OrderOfVanishing.MeromorphicSection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Lattice
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank

/-!
# Gysin homomorphisms from ideal-sheaf quotients

A locally principal closed subscheme equipped with an invertible module and a quotient of its
pulled-back ideal sheaf carries an explicit degree-lowering Gysin homomorphism.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Function Set Topology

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
