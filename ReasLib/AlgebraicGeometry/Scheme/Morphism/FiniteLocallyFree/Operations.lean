/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Operations
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyOfType
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.FiniteEvaluation

import Mathlib.RingTheory.RingHom.FinitePresentation

/-!
# Operations on finite locally free scheme morphisms

This file contains characterization, composition, base-change, and
constant-rank decomposition APIs for finite locally free scheme morphisms.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open TopologicalSpace

universe u

namespace AlgebraicGeometry

section

variable {X S : Scheme.{u}} {f : X ⟶ S}

set_option backward.isDefEq.respectTransparency false in
private theorem exists_affine_finiteFree_of_isFiniteLocallyFree
    (h : IsFiniteLocallyFree f) (x : X) :
    ∃ (V : S.affineOpens) (U : X.affineOpens) (_ : x ∈ (U : X.Opens))
      (e : U ≤ f ⁻¹ᵁ V), (f.appLE V U e).hom.FiniteFree := by
  classical
  let : IsFiniteLocallyFree f := h
  let : ∀ U : S.Opens,
      HasWeakSheafify ((Opens.grothendieckTopology S).over U)
        AddCommGrpCat.{u} := fun U ↦ inferInstance
  let : ∀ U : S.Opens,
      ((Opens.grothendieckTopology S).over U).WEqualsLocallyBijective
        AddCommGrpCat.{u} := fun U ↦ inferInstance
  obtain ⟨q, hfree, hfinite⟩ := h.pushforward_isFiniteLocallyFree.exists_data
  let := hfree
  have hcover : (⨆ i, q.X i) = ⊤ := by
    simpa only [Opens.coversTop_iff, IsOpenCover] using q.coversTop
  have hx : f x ∈ ⨆ i, q.X i := by rw [hcover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  obtain ⟨V, hV, hxV, hVi⟩ := exists_isAffineOpen_mem_and_subset hi
  let := hfinite.isFiniteType i
  let : Algebra (Γ(S, V)) (Γ(X, f ⁻¹ᵁ V)) := (f.app V).hom.toAlgebra
  let b := (q.generators i).basis (Opposite.op (Over.mk (homOfLE hVi)))
  have hmap : (f.app V).hom.FiniteFree :=
    ⟨Module.Finite.of_basis b, Module.Free.of_basis b⟩
  exact ⟨⟨V, hV⟩, ⟨f ⁻¹ᵁ V, hV.preimage f⟩, hxV, le_rfl,
    by simpa [Scheme.Hom.appLE] using hmap⟩

set_option backward.isDefEq.respectTransparency false in
/-- A finite locally free morphism is finite. Local finite bases evaluate to finite bases
of section algebras on an affine cover; finiteness then descends along that cover. -/
theorem IsFiniteLocallyFree.isFinite
    [h : IsFiniteLocallyFree f] :
    IsFinite f := by
  classical
  let : ∀ U : S.Opens,
      HasWeakSheafify ((Opens.grothendieckTopology S).over U)
        AddCommGrpCat.{u} := fun U ↦ inferInstance
  let : ∀ U : S.Opens,
      ((Opens.grothendieckTopology S).over U).WEqualsLocallyBijective
        AddCommGrpCat.{u} := fun U ↦ inferInstance
  obtain ⟨q, hfree, hfinite⟩ := h.pushforward_isFiniteLocallyFree.exists_data
  let := hfree
  let T := {V : S.affineOpens // ∃ i : q.I, (V : S.Opens) ≤ q.X i}
  have hqcover : (⨆ i, q.X i) = ⊤ := by
    simpa only [Opens.coversTop_iff, IsOpenCover] using q.coversTop
  have hcover : (⨆ V : T, (V.1 : S.Opens)) = ⊤ := by
    apply top_le_iff.mp
    intro x _
    have hx : x ∈ ⨆ i, q.X i := by rw [hqcover]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨V, hV, hxV, hVi⟩ := exists_isAffineOpen_mem_and_subset hi
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, i, hVi⟩, hxV⟩
  apply HasAffineProperty.of_iSup_eq_top (P := @IsFinite) (fun V : T ↦ V.1) hcover
  intro V
  obtain ⟨i, hVi⟩ := V.2
  let := hfinite.isFiniteType i
  let : Algebra (Γ(S, V.1)) (Γ(X, f ⁻¹ᵁ V.1)) := (f.app V.1).hom.toAlgebra
  let b := (q.generators i).basis (Opposite.op (Over.mk (homOfLE hVi)))
  have hmap : (f.app V.1).hom.Finite := Module.Finite.of_basis b
  refine ⟨V.1.2.preimage f, ?_⟩
  have htop : (f ∣_ V.1).appTop =
      V.1.1.topIso.hom ≫ f.app V.1 ≫ (f ⁻¹ᵁ V.1).topIso.inv := by
    simp [Scheme.Hom.app_eq_appLE]
  rw [htop, CommRingCat.hom_comp, CommRingCat.hom_comp]
  exact (RingHom.Finite.of_surjective _
    (ConcreteCategory.bijective_of_isIso (f ⁻¹ᵁ V.1).topIso.inv).2).comp
      (hmap.comp (RingHom.Finite.of_surjective _
        (ConcreteCategory.bijective_of_isIso V.1.1.topIso.hom).2))

/-- A finite locally free morphism is flat. -/
theorem IsFiniteLocallyFree.flat
    [h : IsFiniteLocallyFree f] :
    Flat f := by
  apply (HasRingHomProperty.iff_exists_appLE (P := @Flat)
    (RingHom.Flat.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.Flat.holdsForLocalizationAway).left).mpr
  intro x
  obtain ⟨V, U, hx, e, hfree⟩ := exists_affine_finiteFree_of_isFiniteLocallyFree h x
  refine ⟨V, U, hx, e, ?_⟩
  let := (f.appLE V U e).hom.toAlgebra
  let := hfree.2
  exact (inferInstance : Module.Flat (Γ(S, V)) (Γ(X, U)))

/-- A finite locally free morphism is locally of finite presentation. -/
theorem IsFiniteLocallyFree.locallyOfFinitePresentation
    [h : IsFiniteLocallyFree f] :
    LocallyOfFinitePresentation f := by
  apply (HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation)
    (RingHom.finitePresentation_stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finitePresentation_holdsForLocalizationAway).left).mpr
  intro x
  obtain ⟨V, U, hx, e, hfree⟩ := exists_affine_finiteFree_of_isFiniteLocallyFree h x
  refine ⟨V, U, hx, e, ?_⟩
  let := (f.appLE V U e).hom.toAlgebra
  let : Module.Finite (Γ(S, V)) (Γ(X, U)) := hfree.1
  let := hfree.2
  let := Module.finitePresentation_of_projective (Γ(S, V)) (Γ(X, U))
  exact (inferInstance : Algebra.FinitePresentation (Γ(S, V)) (Γ(X, U)))

attribute [instance] IsFiniteLocallyFree.isFinite

attribute [instance] IsFiniteLocallyFree.flat

attribute [instance] IsFiniteLocallyFree.locallyOfFinitePresentation

/-- A finite locally free morphism satisfies the affine-local finite-free ring-map condition. -/
theorem IsFiniteLocallyFree.locallyOfType_ringHomFiniteFree
    [h : IsFiniteLocallyFree f] :
    LocallyOfType RingHom.FiniteFree f := by
  constructor
  intro x
  obtain ⟨V, U, hx, e, hfree⟩ := exists_affine_finiteFree_of_isFiniteLocallyFree h x
  exact ⟨U, hx, V, e, hfree⟩

attribute [instance] IsFiniteLocallyFree.locallyOfType_ringHomFiniteFree

end

namespace IsFiniteLocallyFree

end IsFiniteLocallyFree

section

variable {X S : Scheme.{u}}

end

end AlgebraicGeometry
