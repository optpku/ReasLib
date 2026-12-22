/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
public import ReasLib.CategoryTheory.Fibered.InSets.Bicategory
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Comparison
public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic

/-!
# Openness of versality

A category fibred in groupoids over a locally Noetherian scheme satisfies
openness of versality when versality at a finite type point spreads to an open
neighbourhood of finite type points. A 1-morphism satisfies the same axiom
when every slice 2-fibre product does.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

private theorem fullyFaithful_isCartesian
    {C D : Type*} [Category C] [Category D] (p : C ⥤ D) (hp : p.FullyFaithful)
    {R S : D} (f : R ⟶ S) {a b : C} (φ : a ⟶ b) [p.IsHomLift f φ] :
    p.IsCartesian f φ := by
  subst_hom_lift p f φ
  clear a b R S
  constructor
  intro a' φ' hφ'
  have ha := IsHomLift.domain_eq p (p.map φ) φ'
  let χ : a' ⟶ a := hp.preimage (eqToHom ha)
  have hχ : p.IsHomLift (𝟙 (p.obj a)) χ := by
    apply IsHomLift.of_fac' p _ _ ha rfl
    simp [χ]
  refine ⟨χ, ⟨hχ, ?_⟩, ?_⟩
  · show χ ≫ φ = φ'
    apply hp.map_injective
    simp only [p.map_comp, χ, hp.map_preimage]
    simpa using (IsHomLift.fac' p (p.map φ) φ').symm
  · change ∀ ψ, p.IsHomLift (𝟙 (p.obj a)) ψ ∧ ψ ≫ φ = φ' → ψ = χ
    intro ψ hψ
    letI := hψ.1
    apply hp.map_injective
    simpa [χ] using IsHomLift.fac' p (𝟙 (p.obj a)) ψ

private theorem iteratedSliceForward_inGroupoids
    {C : Type*} [Category C] {S : C} (V : Over S) :
    Functor.IsFibered.InGroupoids (Over.iteratedSliceForward V) := by
  let F := Over.iteratedSliceForward V
  let hF : F.FullyFaithful := (Over.iteratedSliceEquiv V).fullyFaithfulFunctor
  change Functor.IsFibered.InGroupoids F
  refine { exists_isCartesian' := ?_, comp := ?_, all_isCartesian := ?_ }
  · intro a R f
    let b := (Over.iteratedSliceBackward V).obj R
    let φ : b ⟶ a := hF.preimage f
    have hφ : F.IsHomLift f φ := by
      apply IsHomLift.of_fac' F _ _ rfl rfl
      simpa [φ] using hF.map_preimage f
    exact ⟨b, φ, fullyFaithful_isCartesian F hF f φ⟩
  · intro R S T f g a b c φ ψ hφ hψ
    exact fullyFaithful_isCartesian F hF (f ≫ g) (φ ≫ ψ)
  · intro a b φ
    exact fullyFaithful_isCartesian F hF (F.map φ) φ

namespace OpennessOfVersality

end OpennessOfVersality

end AlgebraicGeometry.GroupoidsOver

namespace AlgebraicGeometry.Groupoids.Hom

open AlgebraicGeometry.GroupoidsOver

namespace OpennessOfVersality

end OpennessOfVersality

end AlgebraicGeometry.Groupoids.Hom
