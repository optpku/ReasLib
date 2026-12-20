/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.PolynomialTower.StandardResolution
public import ReasLib.Algebra.PolynomialTower.Differentials
public import ReasLib.RingTheory.RingHom.Product
public import ReasLib.RingTheory.CotangentComplex.Transitivity
public import ReasLib.Algebra.Homology.HomologicalComplex.Restriction
public import ReasLib.AlgebraicTopology.SimplicialObject.ModuleCochain
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Comparison of standard and tensor polynomial resolutions

Coefficient change and tensor inclusion compare the standard resolution with
tensor base changes of standard resolutions. Their differential complexes are
identified by the resulting quasi-isomorphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.SimplicialObject
open AlgebraicTopology HomologicalComplex Algebra Algebra.PolynomialSite
open CommAlgCat.Over.Polynomial.Site
open scoped TensorProduct

noncomputable section

universe u q

set_option backward.privateInPublic true

namespace Algebra.CotangentComplex

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

private def relativeQ (X : PolynomialTower A B C) : CommAlgCat X.P :=
  @CommAlgCat.of X.P _ X.Q _ X.algebraPQ

private def relativeB (X : PolynomialTower A B C) : CommAlgCat X.P :=
  @CommAlgCat.of X.P _ B _ X.toB.hom.toRingHom.toAlgebra

end Algebra.CotangentComplex
