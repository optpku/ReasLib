/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import Mathlib.Algebra.Homology.LocalCohomology
public import ReasLib.RingTheory.Ideal.MinimalPrime.TopDimension
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Sections over neighborhoods in affine algebraization

For an affine algebraization setup, `idealOnOpen` restricts the ideal sheaf to
the open complement, and `OpenNeighborhoods` indexes the opens containing
the resulting closed fiber. Given a module sheaf on the complement,
`neighborhoodSectionsDiagram` sends each such open to its underlying set of
sections, with restriction maps for inclusions of opens.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open SheafOfModules.RingedSite.IdealSheaf
open localCohomology

noncomputable section

universe u

namespace AlgebraicGeometry.AffineAlgebraizationSetup

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/-- The ideal of a setup restricted to its open complement. -/
abbrev idealOnOpen (S : AffineAlgebraizationSetup A) : S.U.toScheme.IdealSheafData :=
  (Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι

/-- The open neighborhoods of the restricted closed fiber inside the open complement. -/
abbrev OpenNeighborhoods (S : AffineAlgebraizationSetup A) :=
  { V : S.U.toScheme.Opens // ((idealOnOpen S).support : Set S.U) ⊆ V }

/-- The diagram of sections over open neighborhoods of the restricted closed fiber. -/
abbrev neighborhoodSectionsDiagram (S : AffineAlgebraizationSetup A)
    (M : S.U.toScheme.Modules) : (OpenNeighborhoods S)ᵒᵖ ⥤ Type u :=
  (OrderHom.Subtype.val
      (fun V : S.U.toScheme.Opens ↦ ((idealOnOpen S).support : Set S.U) ⊆ V)).toFunctor.op ⋙
    M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat

end AlgebraicGeometry.AffineAlgebraizationSetup
