/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Subobject/Basic.lean
  StacksCore/CategoryTheory/Subobject/Lattice.lean
-/

module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Subobject.MonoOver
import ReasLib.Tactic.StacksAttribute

/-! # Transport and order on subobject lattices -/

@[expose] public section

namespace CategoryTheory.Subobject

open Limits

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- If two monomorphisms into `B` define the same subobject, then any morphism relating
them is an isomorphism. This is the contrapositive of `Subobject.mk_lt_mk_iff_of_comm`. -/
lemma isIso_of_mk_eq_mk {B A₁ A₂ : C} {i₁ : A₁ ⟶ B} {i₂ : A₂ ⟶ B} [Mono i₁] [Mono i₂]
    (f : A₁ ⟶ A₂) (fac : f ≫ i₂ = i₁) (h : mk i₁ = mk i₂) : IsIso f :=
  not_not.mp ((mk_lt_mk_iff_of_comm f fac).not.mp (by rw [h]; exact lt_irrefl _))

/-- An equivalence of categories induces an order isomorphism of subobject lattices. -/
noncomputable def orderIsoCongr (e : C ≌ D) (X : C) :
    Subobject X ≃o Subobject (e.functor.obj X) :=
  (lowerEquivalence (MonoOver.congr X e)).toOrderIso

/-- Pushing `A`, viewed as a subobject of `B`, forward along `B ↪ X` recovers `A`. -/
lemma map_arrow_mk_ofLE {X : C} {A B : Subobject X} (h : A ≤ B) :
    (map B.arrow).obj (mk (ofLE A B h)) = A := by
  rw [map_mk]
  exact (mk_eq_mk_of_comm _ A.arrow (Iso.refl _) (by simp)).trans (mk_arrow A)

/-- The adjunction `exists f ⊣ pullback f` between subobject lattices, in `≤` form:
`f(X') ⊆ Y'` if and only if `X' ⊆ f⁻¹(Y')`. -/
lemma exists_le_iff_le_pullback [HasImages C] [HasPullbacks C] {X Y : C} (f : X ⟶ Y)
    (X' : Subobject X) (Y' : Subobject Y) :
    («exists» f).obj X' ≤ Y' ↔ X' ≤ (pullback f).obj Y' :=
  (existsPullbackAdj f).gc.le_iff_le

end CategoryTheory.Subobject

namespace CategoryTheory.Subobject

open Limits

variable {C : Type*} [Category* C]

/-- Pushing the top subobject of `B` forward along `B ↪ X` recovers `B`. -/
lemma map_arrow_top {X : C} (B : Subobject X) : (map B.arrow).obj ⊤ = B := by
  rw [map_top, mk_arrow]

/-- A subobject is `⊥` iff its underlying object is initial; mirrors `Subobject.isIso_iff_mk_eq_top`
and `Subobject.mk_eq_bot_iff_zero`. -/
theorem mk_eq_bot_iff_nonempty_isInitial [HasInitial C] [InitialMonoClass C]
    {A B : C} (f : A ⟶ B) [Mono f] : Subobject.mk f = ⊥ ↔ Nonempty (IsInitial A) := by
  rw [Subobject.bot_eq_initial_to]
  refine ⟨fun h => ⟨initialIsInitial.ofIso (Subobject.isoOfMkEqMk _ _ h).symm⟩, fun ⟨hA⟩ => ?_⟩
  exact Subobject.mk_eq_mk_of_comm _ _ (hA.uniqueUpToIso initialIsInitial) (hA.hom_ext _ _)

/-! ### Transport of subobjects along a monomorphism and along preimages

For a monomorphism `n : Y ⟶ A` and a subobject `X` of `Y`, `n(X)` is represented by
`X.arrow ≫ n` (`map_obj_eq_mk`), so its underlying object is that of `X` (`mapObjIso`,
compatible with the inclusions: `mapObjIso_hom_arrow`, `mapObjIso_inv_arrow`, and
`mapObjIso_hom_comp_arrow` for `n = B.arrow`, where `n(X) ≤ B`: `map_arrow_obj_le`); the
restrictions of a morphism `q` to preimages are compatible with the inclusions
(`ofLE_pullback_comp_pullbackπ`). Used for the towers of Stacks 011N
(`ReasLib.Algebra.Homology.SpectralSequence.Tower`). -/

section Map

variable {Y A : C} (n : Y ⟶ A) [Mono n]

/-- Pushing a subobject `X` of `Y` forward along a monomorphism `n : Y ⟶ A` gives the subobject
of `A` represented by `X.arrow ≫ n`. -/
lemma map_obj_eq_mk (X : Subobject Y) : (map n).obj X = mk (X.arrow ≫ n) :=
  (congrArg (map n).obj (mk_arrow X).symm).trans (map_mk X.arrow n)

/-- The underlying object of `n(X)` is that of `X`, for a monomorphism `n`. -/
noncomputable def mapObjIso (X : Subobject Y) : ((map n).obj X : C) ≅ (X : C) :=
  isoOfEq _ _ (map_obj_eq_mk n X) ≪≫ underlyingIso (X.arrow ≫ n)

/-- The identification `n(X) ≅ X` is compatible with the inclusions into `A`. -/
@[reassoc (attr := simp)]
lemma mapObjIso_hom_arrow (X : Subobject Y) :
    (mapObjIso n X).hom ≫ X.arrow ≫ n = ((map n).obj X).arrow := by
  simp [mapObjIso, underlyingIso_hom_comp_eq_mk]

/-- The identification `n(X) ≅ X` is compatible with the inclusions into `A`. -/
@[reassoc (attr := simp)]
lemma mapObjIso_inv_arrow (X : Subobject Y) :
    (mapObjIso n X).inv ≫ ((map n).obj X).arrow = X.arrow ≫ n := by
  rw [← mapObjIso_hom_arrow n X, Iso.inv_hom_id_assoc]

end Map

section MapArrow

variable {A : C} (B : Subobject A)

/-- A subobject of `B ⊆ A`, pushed forward into `A`, is contained in `B`. -/
lemma map_arrow_obj_le (X : Subobject (B : C)) : (map B.arrow).obj X ≤ B :=
  ((map B.arrow).monotone le_top).trans_eq (map_arrow_top B)

/-- For `X ⊆ B ⊆ A`, the identification `B.arrow(X) ≅ X` followed by `X ⊆ B` is the
inclusion `B.arrow(X) ⊆ B`. -/
@[reassoc (attr := simp)]
lemma mapObjIso_hom_comp_arrow (X : Subobject (B : C)) :
    (mapObjIso B.arrow X).hom ≫ X.arrow = ofLE _ B (map_arrow_obj_le B X) := by
  rw [← cancel_mono B.arrow, ofLE_arrow, Category.assoc, mapObjIso_hom_arrow]

end MapArrow

section Pullback

variable [HasPullbacks C] {Y E : C} (q : Y ⟶ E)

/-- The restrictions of `q` to the preimages of `X' ≤ Y'` are compatible with the inclusions. -/
@[reassoc]
lemma ofLE_pullback_comp_pullbackπ {X' Y' : Subobject E} (h : X' ≤ Y') :
    ofLE _ _ ((pullback q).monotone.imp h) ≫ pullbackπ q Y' = pullbackπ q X' ≫ ofLE X' Y' h := by
  rw [← cancel_mono Y'.arrow, Category.assoc, (isPullback q Y').w, ofLE_arrow_assoc,
    Category.assoc, ofLE_arrow, (isPullback q X').w]

end Pullback

end CategoryTheory.Subobject
