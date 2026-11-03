/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.TensorComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Coherent.Representative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.OrdinaryColimit
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Properties
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Duality
public import ReasLib.CategoryTheory.Filtration.ZeroObject

/-! Canonical links between the proper dual tensor tower and its bounded
termwise-coherent Deligne presentation. -/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open RingedSpace.ModuleDerived.KFlat Scheme.Modules
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport.IdealDuality

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]

-- Local instance justification (defeq pin): sourceSystem exposes D(X.Modules), whereas the canonical K-flat instance is indexed by the definitionally equal ringed-space presentation; pin that exact canonical structure.

-- Local instance justification (defeq pin): use the same K-flat symmetry for braiding the scheme-module tensor stages; this adds no alternate tensor data.

variable (q : X ⟶ Spec (CommRingCat.of k)) [IsProper q]

open DerivedCategory.TStructure Scheme.ModuleDerived.Cohomology

/-- The tensor cohomology limit is identified with the bounded Deligne
cohomology limit by the specified tensor comparison and its realized inverse. -/
def throughLimitIso {k : Type u} [Field k]
    {A B : PNatInverseSystem (ModuleCat.{u} k)} {T : ModuleCat.{u} k}
    (e : A ≅ B) (f : limit A ≅ T) : limit B ≅ T :=
  (HasLimit.isoOfNatIso e).symm ≪≫ f

end AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport.IdealDuality
