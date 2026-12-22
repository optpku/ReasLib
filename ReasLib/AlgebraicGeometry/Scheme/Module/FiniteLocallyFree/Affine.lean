/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import ReasLib.RingTheory.Flatness.LocallyFree

/-!
# Affine criteria for finite local freeness of scheme modules

This leaf compares the standard module properties of an `R`-module with the corresponding
properties of its associated quasi-coherent module on `Spec R`.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

attribute [-instance] TopCat.addCommGrpHasWeakSheafifyOver
  TopCat.addCommGrpWEqualsLocallyBijectiveOver in
/-- Finite module generators give a finite local generating family for the associated sheaf.
The relations may be arbitrary; only the generator index is used for finite type. -/
theorem tilde_isFiniteType_of_module_finite
    {R : CommRingCat.{u}} (M : ModuleCat R) [h : Module.Finite R M] :
    SheafOfModules.IsFiniteType (tilde M) := by
  classical
  letI : ∀ U : (Spec R).Opens,
      HasWeakSheafify ((Opens.grothendieckTopology (Spec R)).over U)
        AddCommGrpCat.{u} := fun U ↦ inferInstance
  letI : ∀ U : (Spec R).Opens,
      ((Opens.grothendieckTopology (Spec R)).over U).WEqualsLocallyBijective
        AddCommGrpCat.{u} := fun U ↦ inferInstance
  obtain ⟨s, hs⟩ := h
  let P := presentationTilde M (s : Set M) hs
    (LinearMap.ker (Finsupp.linearCombination R ((↑) : s → M))) (Submodule.span_eq _)
  refine ⟨P.generators.localGeneratorsData, ⟨fun U ↦ ⟨?_⟩⟩⟩
  change Finite s
  infer_instance

attribute [-instance] TopCat.addCommGrpHasWeakSheafifyOver
  TopCat.addCommGrpWEqualsLocallyBijectiveOver in
/-- The associated module sheaf of a finitely presented module is finitely presented. -/
instance instIsFinitePresentationTilde
    {R : CommRingCat.{u}} (M : ModuleCat R) [Module.FinitePresentation R M] :
    SheafOfModules.IsFinitePresentation (tilde M) := by
  classical
  letI : ∀ U : (Spec R).Opens,
      HasWeakSheafify ((Opens.grothendieckTopology (Spec R)).over U)
        AddCommGrpCat.{u} := fun U ↦ inferInstance
  letI : ∀ U : (Spec R).Opens,
      ((Opens.grothendieckTopology (Spec R)).over U).WEqualsLocallyBijective
        AddCommGrpCat.{u} := fun U ↦ inferInstance
  obtain ⟨s, hs, t, ht⟩ := Module.FinitePresentation.out (R := R) (M := M)
  let P := presentationTilde M (s : Set M) hs (t : Set (s →₀ R)) ht
  refine ⟨P.quasicoherentData, ⟨fun U ↦ ⟨⟨?_⟩, ⟨?_⟩⟩⟩⟩
  · change Finite s
    infer_instance
  · change Finite t
    infer_instance

end AlgebraicGeometry.Scheme.Modules
