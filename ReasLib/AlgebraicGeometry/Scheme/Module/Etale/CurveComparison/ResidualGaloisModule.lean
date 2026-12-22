/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.Cyclotomic
public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.OverField
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.GaloisComparison
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.FiniteEtale.FieldComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocallyConstantPullback
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Definition
public import ReasLib.RepresentationTheory.Coinvariants

/-!
# Residual Galois action on geometric coinvariants

Arithmetic lifts use the geometric-arithmetic exact sequence and the prescribed
algebraic-closure fibre comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.Scheme.Etale AlgebraicGeometry.Scheme.GeometricPoint
open scoped MonoidAlgebra

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open CategoryTheory.Action.ModuleCat

variable {k : Type u} [Field k]
variable {Λ : Type (u + 1)} [Ring Λ]
variable (X : SchemeOverField k)
variable [ConnectedSpace X.left] [ConnectedSpace (geometricBaseChange X)]
variable [ConnectedSpace (Spec (CommRingCat.of k))]
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]

/-- The morphism `Spec(xbar.K) ⟶ Spec k̄` induced by the structure map of `X_{k̄}`. -/
def geometricPointToSpecClosure (xbar : GeometricPoint (geometricBaseChange X)) :
    Spec (CommRingCat.of xbar.K) ⟶ Spec (CommRingCat.of (AlgebraicClosure k)) :=
  xbar.hom ≫ FieldExtension.toBase k (AlgebraicClosure k) X.hom

end AlgebraicGeometry.SchemeOverField
