/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.PolynomialTower.StandardResolution
public import ReasLib.Algebra.PolynomialTower.Differentials
public import ReasLib.AlgebraicTopology.SimplicialObject.ModuleCochain
public import ReasLib.RingTheory.RingHom.Product
public import ReasLib.RingTheory.CotangentComplex.Transitivity
public import ReasLib.RingTheory.CotangentComplex.Product
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# The transitivity triangle from standard polynomial resolutions

The differential sequence of functorial standard polynomial squares gives the
cotangent transitivity triangle. Extension along a product projection gives
the reduction from an arbitrary tower map to an injective one.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Algebra.PolynomialSite HomologicalComplex AlgebraicTopology

noncomputable section

universe u

namespace Algebra.CotangentComplex

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

end Algebra.CotangentComplex
