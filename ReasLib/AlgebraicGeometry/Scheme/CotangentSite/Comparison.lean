/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Single
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Functoriality
public import ReasLib.AlgebraicGeometry.Scheme.Module.CotangentComplex.OverRing
public import ReasLib.AlgebraicGeometry.Scheme.CotangentSite.NaiveDifferentials
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.Homology
public import ReasLib.AlgebraicGeometry.Scheme.CotangentSite.StandardResolution

/-!
# Evaluation of `i^* Ω` on standard fibrewise affine spaces

This module constructs the explicit complex `Lπ_!(Ω_{O / underline{Λ}} ⊗_O underline{O}_X)`
on a `Λ`-scheme `X`, obtained by sheafifying `U ↦ (i^* Ω)(A_{n,U})`, and the
canonical identification of `L_{X / Spec Λ}` with that complex in `D(O_X)`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicTopology
open HomologicalComplex
open ComplexShape
open SheafOfModules.RingedSite
open TopologicalSpace
open scoped AlgebraicGeometry Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CotangentSite

variable (Λ : CommRingCat.{u}) (X : Scheme.{u}) [X.Over (Spec Λ)]

/-- The sheafification-unit component `Λ ⟶ underline{Λ}(U)` on the Zariski site of `X`. -/
def constRingSheafUnitApp (U : X.Opensᵒᵖ) :
    Λ ⟶ (Cotangent.constRingSheaf Λ X).obj.obj U :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X.toTopCat) CommRingCat.{u}).unit.app
      ((Functor.const (TopologicalSpace.Opens X.toTopCat)ᵒᵖ).obj Λ)).app U

end AlgebraicGeometry.Scheme.CotangentSite
