/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.QuotientByIdeal.QuotientRing

/-!
# Homological complexes modulo an ideal

Quotienting a module by the multiples of an ideal is functorial, hence may be applied termwise to
any homological complex.  This file provides the explicit quotient-complex model and identifies it
naturally with extension of scalars along the quotient map.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace HomologicalComplex.ModIdeal

variable {A : Type u} [CommRing A]
variable {ι : Type w} {c : ComplexShape ι}

/-- The degree-`i` term of a homological complex modulo `I`. -/
def term (I : Ideal A) (K : HomologicalComplex (ModuleCat.{v} A) c) (i : ι) :
    ModuleCat.{v} (A ⧸ I) :=
  ModuleCat.of (A ⧸ I) (K.X i ⧸ I • (⊤ : Submodule A (K.X i)))

/-- The linear map induced modulo `I` by the differential from degree `i` to degree `j`. -/
def dLinear (I : Ideal A) (K : HomologicalComplex (ModuleCat.{v} A) c) (i j : ι) :
    term I K i →ₗ[A ⧸ I] term I K j :=
  LinearMap.IdealQuotient.map (K.d i j).hom I

/-- The differential of the explicit quotient complex. -/
def d (I : Ideal A) (K : HomologicalComplex (ModuleCat.{v} A) c) (i j : ι) :
    term I K i ⟶ term I K j :=
  ModuleCat.ofHom (dLinear I K i j)

/-- The degree-`i` map induced modulo `I` by a morphism of homological complexes. -/
def mapLinear (I : Ideal A) {K L : HomologicalComplex (ModuleCat.{v} A) c}
    (φ : K ⟶ L) (i : ι) : term I K i →ₗ[A ⧸ I] term I L i :=
  LinearMap.IdealQuotient.map (φ.f i).hom I

/-- Extension of scalars along `A ⟶ A ⧸ I`, applied to homological complexes. -/
abbrev extension (I : Ideal A) :
    HomologicalComplex (ModuleCat.{max u v} A) c ⥤
      HomologicalComplex (ModuleCat.{max u v} (A ⧸ I)) c :=
  (ModuleCat.extendScalars.{u, u, max u v} (Ideal.Quotient.mk I)).mapHomologicalComplex c

end HomologicalComplex.ModIdeal
