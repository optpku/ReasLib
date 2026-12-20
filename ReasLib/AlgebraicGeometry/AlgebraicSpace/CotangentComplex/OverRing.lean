/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentComplex.Transitivity
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients

/-!
# Cotangent complex of an algebraic space over a ring

For a ring `Λ` and an algebraic space `X` over `Spec Λ`, the
constant sheaf `underline{Λ}` on `X_étale` has an algebra map `underline{Λ} ⟶ 𝒪_X`,
giving the sheaf-level cotangent `L_{𝒪_X / underline{Λ}}` and its canonical identification
with `L_{X / Spec Λ}` in `D(𝒪_X)`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Cotangent
open HomologicalComplex
open ComplexShape
open Opposite
open AlgebraicTopology
open SheafOfModules.RingedSite
open scoped Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Cotangent

/-- `Spec Λ` as an algebraic space over itself. -/
abbrev specAsSpace (Λ : CommRingCat.{u}) : AlgebraicSpace (Spec Λ) :=
  ofOver (Over.mk (𝟙 (Spec Λ)))

/-- `specAsSpace Λ` is `Spec Λ` viewed as an algebraic space over itself. -/
theorem specAsSpace_eq (Λ : CommRingCat.{u}) :
    specAsSpace Λ = ofOver (Over.mk (𝟙 (Spec Λ))) :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.Cotangent
