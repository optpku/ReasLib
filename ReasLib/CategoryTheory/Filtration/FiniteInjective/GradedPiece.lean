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

public import ReasLib.CategoryTheory.Filtration.Complex.Finite
public import ReasLib.CategoryTheory.Filtration.FiniteInjective
public import ReasLib.CategoryTheory.Filtration.GradedPiece.Comparison
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Graded Pieces after Mapping Finite Filtered-Injectives

For a finite filtered-injective object, every successor inclusion is split because its source
stage is injective.  Consequently every additive functor preserves the corresponding cokernel.
This file packages the resulting comparison between mapping a filtration before taking a graded
piece and mapping the graded piece itself.  The comparison is exposed first on objects and then
as a natural isomorphism, independently of complexes or derived functors.
-/

@[expose] public section

open Opposite

open CategoryTheory CategoryTheory.Limits ZeroObject

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.FilteredObject.Finite.FilteredInjective.GradedPiece

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [F.PreservesMonomorphisms]

/-- Stage injectivity obtained directly from the input finite filtration and its injective
graded pieces. This complete proof supplies the existence certificate used by `gradedSection`.
It is kept here so that the section's data do not depend on a deferred stage-injectivity proof. -/
theorem stageInjective_proof (I : FilteredInjective.category A) (p : ℤ) :
    Injective (I.obj.obj.filtration.obj (op p)) := by
  let _ := I.obj.property
  obtain ⟨⟨b⟩, hb⟩ := Filtration.HasBotStep.exists_isZero I.obj.obj.filtration
  have step (q : ℤ) (hq : Injective (I.obj.obj.filtration.obj (op (q + 1)))) :
      Injective (I.obj.obj.filtration.obj (op q)) := by
    let f := I.obj.obj.filtration.step (FilteredObject.succHom q)
    let _ : Mono f := by
      dsimp [f]
      infer_instance
    let S := ShortComplex.cokernelSequence f
    let _ : Mono S.f := by
      change Mono f
      infer_instance
    let _ : Injective S.X₁ := hq
    let _ : Injective S.X₃ := I.property.injective q
    let s := ShortComplex.Splitting.ofExactOfRetraction S
      (ShortComplex.cokernelSequence_exact f)
      (Injective.factorThru (𝟙 S.X₁) S.f) (Injective.comp_factorThru (𝟙 S.X₁) S.f)
      (inferInstance : Epi S.g)
    exact Injective.of_iso s.isoBinaryBiproduct.symm inferInstance
  let upper := max b p
  have hupper := I.obj.obj.filtration.isZero_obj_of_le (le_max_left b p) hb
  have base : Injective (I.obj.obj.filtration.obj (op upper)) :=
    Injective.of_iso hupper.isoZero.symm inferInstance
  have all (n : ℕ) : Injective (I.obj.obj.filtration.obj (op (upper - n))) := by
    induction n with
    | zero => simpa only [Nat.cast_zero, sub_zero] using base
    | succ n ih =>
      have heq : upper - (n + 1 : ℕ) + 1 = upper - n := by omega
      exact step (upper - (n + 1 : ℕ)) (heq.symm ▸ ih)
  have heq : upper - ((upper - p).toNat : ℤ) = p := by
    dsimp [upper]
    omega
  exact heq ▸ all (upper - p).toNat

/-- A section of the original graded-piece projection, obtained by descending `1 - r i`,
where `r` is an injective retraction of the successor inclusion `i`. -/
noncomputable def gradedSection (I : FilteredInjective.category A) (p : ℤ) :
    (FilteredObject.gr p).obj I.obj.obj ⟶ I.obj.obj.filtration.obj (op p) := by
  let _ : Injective (I.obj.obj.filtration.obj (op (p + 1))) := stageInjective_proof I (p + 1)
  let i := I.obj.obj.filtration.step (FilteredObject.succHom p)
  let r := Injective.factorThru (𝟙 _) i
  have hr : i ≫ r = 𝟙 _ := Injective.comp_factorThru (𝟙 _) i
  exact cokernel.desc i (𝟙 _ - r ≫ i) (by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hr,
      Category.id_comp, sub_self])

/-- The chosen section splits the original graded-piece projection. -/
@[reassoc (attr := simp)]
theorem gradedSection_π (I : FilteredInjective.category A) (p : ℤ) :
    gradedSection I p ≫ cokernel.π (I.obj.obj.filtration.step (FilteredObject.succHom p)) = 𝟙 _ := by
  change gradedSection I p ≫ cokernel.π (I.obj.obj.filtration.step (FilteredObject.succHom p)) =
    𝟙 (cokernel (I.obj.obj.filtration.step (FilteredObject.succHom p)))
  apply (cancel_epi (cokernel.π (I.obj.obj.filtration.step (FilteredObject.succHom p)))).1
  simp only [gradedSection, ← Category.assoc, cokernel.π_desc]
  simp only [Preadditive.sub_comp, Category.id_comp, Category.comp_id, Category.assoc,
    cokernel.condition, comp_zero, sub_zero]

/-- The `p`-th graded-piece functor on finite filtered-injective objects. -/
@[stacks 05U0 "graded-piece functor on finite filtered-injectives"]
noncomputable abbrev functor (p : ℤ) : FilteredInjective.category A ⥤ A :=
  FilteredInjective.inclusion A ⋙ FilteredObject.Finite.inclusion A ℤᵒᵖ ⋙ FilteredObject.gr p

/-- The functor obtained by first taking a graded piece of a finite filtered-injective object
and then applying `F`. -/
@[stacks 05U0 "termwise mapped graded-piece functor on finite filtered-injectives"]
noncomputable abbrev termwiseFunctor (p : ℤ) : FilteredInjective.category A ⥤ B :=
  functor (A := A) p ⋙ F

end CategoryTheory.FilteredObject.Finite.FilteredInjective.GradedPiece
