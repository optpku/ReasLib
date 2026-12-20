/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ProjectionFormula.CohomologyComparison
public import ReasLib.CategoryTheory.Monoidal.Closed.Dualizable
public import ReasLib.CategoryTheory.Monoidal.Closed.Triangulated

/-!
# Cohomology transformations for the projection formula

A derived-valued delta functor gives a cohomology functor in each integer
degree on quasi-coherent coefficient modules. This module packages
degreewise natural transformations between these cohomology functors that
commute with the connecting maps of short exact sequences of
quasi-coherent modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.DerivedCategory CategoryTheory.MonoidalClosed
open RingedSpace.Module.Derived RingedSpace.ModuleDerived

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace ModuleDerived
namespace ProjectionFormula

/-- Degree-`i` cohomology of a derived-valued delta functor, restricted to
quasicoherent coefficient modules. -/
noncomputable def qcCohomology {S : Scheme.{u}}
    (D : DeltaFunctor S.Modules (DerivedCategory AddCommGrpCat.{u})) (i : ℤ) :
    Scheme.QCoh S ⥤ AddCommGrpCat.{u} :=
  Scheme.QCoh.inclusion S ⋙ D.toFunctor ⋙
    DerivedCategory.homologyFunctor AddCommGrpCat.{u} i

/-- An integer-graded natural transformation on quasicoherent coefficients that
commutes with the connecting maps of short exact sequences. -/
structure CohomologyTransform {S : Scheme.{u}}
    (D₁ D₂ : DeltaFunctor S.Modules (DerivedCategory AddCommGrpCat.{u})) where
  /-- The natural transformation in cohomological degree `i`. -/
  app (i : ℤ) : qcCohomology D₁ i ⟶ qcCohomology D₂ i
  /-- Compatibility of the degreewise transformations with connecting maps. -/
  boundary (T : ShortComplex S.Modules) (hT : T.ShortExact)
      (hT₁ : T.X₁.IsQuasicoherent) (hT₂ : T.X₂.IsQuasicoherent)
      (hT₃ : T.X₃.IsQuasicoherent) (i : ℤ) :
    CommSq ((app i).app ⟨T.X₃, hT₃⟩) (boundaryMap D₁ hT i)
      (boundaryMap D₂ hT i) ((app (i + 1)).app ⟨T.X₁, hT₁⟩)

end ProjectionFormula
end ModuleDerived
end Scheme
end AlgebraicGeometry
