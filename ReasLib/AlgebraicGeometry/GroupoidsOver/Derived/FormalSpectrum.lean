/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.BaseChange
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.CategoryTheory.InverseSystem.Milnor
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
public import ReasLib.RingTheory.Topology.WeaklyAdmissible
public import ReasLib.AlgebraicGeometry.GroupoidsOver.AffineSite
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.Chaotic
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.Closure
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sections.BaseChange
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.AlgebraicGeometry.FormalSpectrum.QuotientDiagram

/-!
# Comparison of `QC(Spf(A))` with derived-complete complexes

Infinitesimal stages `Spec(A ⧸ I^{n+1})` of `Spf(A)` determine derived sections of a
quasi-coherent object. The comparison functor to `D_comp(A, I)` is the Milnor homotopy
limit of that inverse system, realized as the mapping cocone of `1 - shift` on the
product of the stage complexes in `DerivedCategory (ModuleCat.{u+1} A)`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AffineFormalAlgebraicSpace
open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization
open CategoryTheory.ModulesOnCategory CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {A : Type u}
variable [CommRing A] [TopologicalSpace A] [TopologicalRing.IsAdicRing A]
variable [HasWeakSheafify (Scheme.fppfTopology.over S) (Type u)]

/-- The quotient map `A → A ⧸ I^{n+1}`, lifted to `ULift`. -/
def stageStructureRingHom (I : Ideal A) (n : ℕ) :
    A →+* ULift.{u + 1, u} (A ⧸ I ^ (n + 1)) :=
  (ULift.ringEquiv.symm :
      (A ⧸ I ^ (n + 1)) ≃+* ULift.{u + 1, u} (A ⧸ I ^ (n + 1))).toRingHom.comp
    (Ideal.Quotient.mk (I ^ (n + 1)))

/-- `stageStructureRingHom n` is the universe lift of the quotient map `A → A ⧸ I^{n+1}`. -/
theorem stageStructureRingHom_eq (I : Ideal A) (n : ℕ) :
    stageStructureRingHom I n =
      (ULift.ringEquiv.symm :
          (A ⧸ I ^ (n + 1)) ≃+* ULift.{u + 1, u} (A ⧸ I ^ (n + 1))).toRingHom.comp
        (Ideal.Quotient.mk (I ^ (n + 1))) :=
  rfl

end AlgebraicGeometry.GroupoidsOver

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver
