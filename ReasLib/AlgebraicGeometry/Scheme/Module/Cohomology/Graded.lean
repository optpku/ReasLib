/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.GradedModule
public import ReasLib.Algebra.Module.Finite.Explicit
public import ReasLib.Algebra.Module.Graded.Decomposition
public import ReasLib.Algebra.Group.Action.NatInt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Module.FiniteType
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology.Map
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiSeparated
import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
import ReasLib.RingTheory.Flatness.LocallyFree.Finite
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.TopDegreeBaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
public import ReasLib.Algebra.Module.Graded.LowerBound
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Generated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Presentation
public import ReasLib.Algebra.DirectSum.InternalGrading
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Localization.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FiniteTypeGeneration
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Relative
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.DegreeOpenSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Reindex
public import Mathlib.CategoryTheory.GradedObject.Braiding
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import Mathlib.CategoryTheory.RepresentedBy
public import Mathlib.AlgebraicGeometry.Sites.Representability
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.AffineOpenBaseChange
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Composition
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.TwistGluing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.GradedPullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of graded module sheaves

This module constructs the total cohomology of a graded module sheaf, its action by a
nonnegatively graded affine algebra, and cohomology of integral twists.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite
open TopologicalSpace
open scoped AlgebraicGeometry DirectSum SheafOfModules.RingedSite.GradedModuleSheaf

noncomputable section

universe u

namespace SheafOfModules.RingedSite.GradedModuleSheaf

/-- The component on an open set of multiplication by a global homogeneous algebra section. -/
@[stacks 0897 "component of the graded cohomology action"]
noncomputable def sectionSmulHomComponent
    {X : Scheme.{u}}
    {pullbackTildeB : GradedAlgebraSheaf.{u, u} X.sheaf}
    (ℱ : GradedModuleSheaf.{u, u} pullbackTildeB)
    (n m : ℤ) (s : (pullbackTildeB.obj m).val.obj (Opposite.op ⊤))
    (U : (Opens X.carrier)ᵒᵖ) :
    (ℱ n).val.obj U ⟶ (ℱ (n + m)).val.obj U :=
  ModuleCat.ofHom ((ℱ.smul n m U).flip
    (((pullbackTildeB.obj m).val.map (homOfLE le_top).op).hom s))

end SheafOfModules.RingedSite.GradedModuleSheaf

namespace AlgebraicGeometry.Scheme.Modules

namespace GradedCohomology

open PullbackTilde

/-- The degree-`n` part of the degree-`p` cohomology of a graded module sheaf. -/
@[stacks 0897 "graded cohomology piece"]
abbrev piece {X : Scheme.{u}}
    [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]
    {pullbackTildeB : GradedAlgebraSheaf.{u, u} X.sheaf}
    (ℱ : GradedModuleSheaf.{u, u} pullbackTildeB) (p : ℕ) (n : ℤ) :
    Type u :=
  (RingedSpace.moduleCohomology (ℱ n) p : Type u)

/-- The total degree-`p` cohomology of a graded module sheaf is the direct sum of the cohomology
of its homogeneous pieces. -/
@[stacks 0897 "total graded cohomology"]
abbrev carrier {X : Scheme.{u}}
    [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]
    {pullbackTildeB : GradedAlgebraSheaf.{u, u} X.sheaf}
    (ℱ : GradedModuleSheaf.{u, u} pullbackTildeB) (p : ℕ) :
    Type u :=
  DirectSum ℤ fun n ↦ piece ℱ p n

end GradedCohomology

end AlgebraicGeometry.Scheme.Modules
