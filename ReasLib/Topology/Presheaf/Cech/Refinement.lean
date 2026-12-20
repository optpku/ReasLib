/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.Refinement
public import ReasLib.Topology.OpenCover.Refinement.Quotient
public import ReasLib.Topology.Presheaf.Cech.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Čech cohomology over the open-cover refinement category

This module first keeps selected open-cover refinements as raw morphisms on Čech complexes.
After passing to cohomology, parallel selections induce equal maps, so the coefficient-valued
diagram descends through `TopologicalSpace.OpenCover.RefinementCategory`.
-/

@[expose] public section

open AlgebraicTopology CategoryTheory TopologicalSpace
open CategoryTheory.Limits

noncomputable section

universe w v u

namespace TopCat.Presheaf.Cech

variable {X : TopCat.{u}}

/-- The Čech cochain complex of an indexed open cover, functorially in an additive presheaf. -/
abbrev complexInCoefficients (𝒰 : OpenCover.{v} X) :
    X.Presheaf AddCommGrpCat.{max u v w} ⥤
      CochainComplex AddCommGrpCat.{max u v w} ℕ :=
  cechComplexFunctor 𝒰.obj

/-- The Čech cochain complex of an indexed open cover with fixed additive coefficients. -/
abbrev complex (𝒰 : OpenCover.{v} X)
    (F : X.Presheaf AddCommGrpCat.{max u v w}) :
    CochainComplex AddCommGrpCat.{max u v w} ℕ :=
  (complexInCoefficients 𝒰).obj F

/-- Degree-`p` Čech cohomology of an indexed open cover, functorially in the coefficient
presheaf. -/
abbrev cohomologyInCoefficients (𝒰 : OpenCover.{v} X) (p : ℕ) :
    X.Presheaf AddCommGrpCat.{max u v w} ⥤ AddCommGrpCat.{max u v w} :=
  complexInCoefficients 𝒰 ⋙
    HomologicalComplex.homologyFunctor AddCommGrpCat.{max u v w}
      (ComplexShape.up ℕ) p

/-- Degree-`p` Čech cohomology of an indexed open cover with fixed additive coefficients. -/
abbrev cohomology (𝒰 : OpenCover.{v} X)
    (F : X.Presheaf AddCommGrpCat.{max u v w}) (p : ℕ) :
    AddCommGrpCat.{max u v w} :=
  (cohomologyInCoefficients 𝒰 p).obj F

/-- A selected open-cover refinement induces a coefficient-natural map of Čech complexes from
the coarse cover to the fine cover. -/
noncomputable abbrev complexMapNatTrans
    {𝒰 𝒱 : OpenCover.{v} X} (r : OpenCover.Refinement 𝒰 𝒱) :
    complexInCoefficients 𝒰 ⟶ complexInCoefficients 𝒱 :=
  formalCoproductCechComplexNatTransOfRefinement
    (A := AddCommGrpCat.{max u v w}) 𝒱.obj 𝒰.obj
      r.toFormalCoproductHom

/-- The Čech-complex map of a selected refinement with fixed additive coefficients. -/
abbrev complexMap {𝒰 𝒱 : OpenCover.{v} X}
    (r : OpenCover.Refinement 𝒰 𝒱)
    (F : X.Presheaf AddCommGrpCat.{max u v w}) :
    complex 𝒰 F ⟶ complex 𝒱 F :=
  (complexMapNatTrans r).app F

/-- A selected open-cover refinement induces a coefficient-natural map on Čech cohomology. -/
noncomputable abbrev cohomologyMapNatTrans
    {𝒰 𝒱 : OpenCover.{v} X} (r : OpenCover.Refinement 𝒰 𝒱) (p : ℕ) :
    cohomologyInCoefficients 𝒰 p ⟶ cohomologyInCoefficients 𝒱 p :=
  Functor.whiskerRight (complexMapNatTrans r)
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{max u v w}
      (ComplexShape.up ℕ) p)

/-- The Čech cohomology map of a selected refinement with fixed additive coefficients. -/
abbrev cohomologyMap {𝒰 𝒱 : OpenCover.{v} X}
    (r : OpenCover.Refinement 𝒰 𝒱)
    (F : X.Presheaf AddCommGrpCat.{max u v w}) (p : ℕ) :
    cohomology 𝒰 F p ⟶ cohomology 𝒱 F p :=
  (cohomologyMapNatTrans r p).app F

end TopCat.Presheaf.Cech

