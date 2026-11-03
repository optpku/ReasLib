/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Tor.Surjective
public import ReasLib.Algebra.PolynomialSite.Resolution
public import ReasLib.AlgebraicTopology.SimplicialObject.PolynomialAugmentation
public import ReasLib.AlgebraicGeometry.RingedSite.Cotangent.PolynomialSiteTor
public import ReasLib.RingTheory.CotangentComplex.Basic
public import ReasLib.RingTheory.Extension.Presentation.LengthTwo.Tor

/-!
# Degree-minus-two cotangent homology

A polynomial resolution computes degree-minus-two cotangent homology as a
kernel-Tor face cokernel. A polynomial presentation gives its explicit tensor
kernel model.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SimplicialObject
open Algebra Algebra.PolynomialSite
open CommAlgCat.Over.Polynomial.Site
open scoped Simplicial

noncomputable section

universe u

namespace Algebra.CotangentComplex

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

end Algebra.CotangentComplex

namespace Algebra.Presentation.LengthTwo

variable {A B ι σ : Type u} [CommRing A] [CommRing B] [Algebra A B]

end Algebra.Presentation.LengthTwo
