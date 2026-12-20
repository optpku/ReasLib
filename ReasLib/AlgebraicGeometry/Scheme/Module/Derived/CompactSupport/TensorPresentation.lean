/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Pro.ModuleLimit
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Category
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.IdealPowerDuality
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.CategoryTheory.Sites.GlobalSections.Terminal
public import ReasLib.CategoryTheory.Limits.ChangeOfIndex
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import ReasLib.Algebra.Category.ModuleCat.FiniteFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials

/-! Canonical links between the proper dual tensor tower and its bounded
termwise-coherent Deligne presentation. -/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open Scheme.Modules
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport.IdealDuality

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]

-- Local instance justification (defeq pin): sourceSystem exposes D(X.Modules), whereas the canonical K-flat instance is indexed by the definitionally equal ringed-space presentation; pin that exact canonical structure.

-- Local instance justification (defeq pin): use the same K-flat symmetry for braiding the scheme-module tensor stages; this adds no alternate tensor data.

variable (q : X ⟶ Spec (CommRingCat.of k)) [IsProper q]

open DerivedCategory.TStructure

/-- The tensor cohomology limit is identified with the bounded Deligne
cohomology limit by the specified tensor comparison and its realized inverse. -/
def throughLimitIso {k : Type u} [Field k]
    {A B : PNatInverseSystem (ModuleCat.{u} k)} {T : ModuleCat.{u} k}
    (e : A ≅ B) (f : limit A ≅ T) : limit B ≅ T :=
  (HasLimit.isoOfNatIso e).symm ≪≫ f

end AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport.IdealDuality
