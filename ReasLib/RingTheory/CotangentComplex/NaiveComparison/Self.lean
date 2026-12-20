/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Canonical
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Derived
public import ReasLib.RingTheory.CotangentComplex.NaiveComparison.Explicit
public import ReasLib.RingTheory.CotangentComplex.Transitivity

/-!
# Under self-presentation vs Generators.self naive cotangent comparison

The categorical self-presentation `A[B] ⟶ B` and the polynomial self-presentation
`Generators.self A B` determine isomorphic two-term naive cotangent complexes.
Degree `0` is identified by `polynomialIso` and `CommRingCat.KaehlerDifferential.map`;
degree `-1` is identified by `Ideal.toCotangent` on the two kernels.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory DerivedCategory HomologicalComplex ComplexShape
open DerivedCategory.TStructure
open Algebra Algebra.Generators Algebra.Extension
open Algebra.CotangentComplex
open Algebra.NaiveCotangent
open CommRingCat.Under.CotangentComplex
open CommRingCat.Under.FreeAlgebra
open scoped ChangeOfRings TensorProduct

namespace RingHom.SquareZeroExtension

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The adjunction unit from polynomial Kähler differentials into the restricted
scalar extension. -/
def selfNaiveCotangentSpaceUnit :
    CommRingCat.KaehlerDifferential (polynomial (CommRingCat.of A) B).hom ⟶
      (ModuleCat.restrictScalars (algebraMap (Generators.self A B).Ring B)).obj
        ((ModuleCat.extendScalars (algebraMap (Generators.self A B).Ring B)).obj
          (CommRingCat.KaehlerDifferential (polynomial (CommRingCat.of A) B).hom)) :=
  (ModuleCat.extendRestrictScalarsAdj
      (algebraMap (Generators.self A B).Ring B)).unit.app
    (CommRingCat.KaehlerDifferential (polynomial (CommRingCat.of A) B).hom)

end SquareZeroExtension

end RingHom
