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
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.SerreVanishing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.TensorPower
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
    (ℱ.obj n).val.obj U ⟶ (ℱ.obj (n + m)).val.obj U :=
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
  (RingedSpace.moduleCohomology (ℱ.obj n) p : Type u)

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
