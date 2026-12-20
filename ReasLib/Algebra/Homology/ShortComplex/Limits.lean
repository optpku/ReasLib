/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Homology/ShortComplex/Products.lean
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.ShortComplex.DiagramHomology
import ReasLib.Tactic.StacksAttribute

/-! # Exact limits and homology of products of short complexes -/

add_to_stacks 060K "products in Ab are exact" instHasExactLimitsOfShapeDiscreteAddCommGrpCat
add_to_stacks 060K "products in Ab are exact (AB4*)" instAB4StarAddCommGrpCat

@[expose] public section

section

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {J : Type u'} [Category.{v'} J]

namespace LimitHomology

/-- The canonical comparison from homology of a limit to the limit of the homology diagram. -/
@[stacks 060K]
noncomputable def iso (S : J ⥤ ShortComplex C) [HasLimit S]
    [PreservesLimit S (homologyFunctor C)] :
    (limit S).homology ≅ limit (S ⋙ homologyFunctor C) :=
  preservesLimitIso (homologyFunctor C) S

end LimitHomology

end CategoryTheory.ShortComplex

end

namespace CategoryTheory.ShortComplex

open Limits

section HasZeroMorphisms

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {I : Type*} (S : I → ShortComplex C)

/-- The family `S` viewed as a short complex in the functor category `Discrete I ⥤ C`. -/
@[implicit_reducible, simps]
def discreteFunctor : ShortComplex (Discrete I ⥤ C) where
  X₁ := Discrete.functor fun i ↦ (S i).X₁
  X₂ := Discrete.functor fun i ↦ (S i).X₂
  X₃ := Discrete.functor fun i ↦ (S i).X₃
  f := Discrete.natTrans fun i ↦ (S i.as).f
  g := Discrete.natTrans fun i ↦ (S i.as).g
  zero := by ext; simp

/-- Evaluating `discreteFunctor S` at `i` gives back `S i`. -/
@[simps!]
def discreteFunctorMapEvaluationIso (i : I) :
    (discreteFunctor S).map ((evaluation (Discrete I) C).obj ⟨i⟩) ≅ S i :=
  isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)

variable [HasProductsOfShape I C]

/-- The product short complex `∏ (S i).X₁ ⟶ ∏ (S i).X₂ ⟶ ∏ (S i).X₃` of a family of short
complexes, with the differentials `Pi.map`. Its `zero` field is the clause of Stacks 060K that
`∏ L_i ⟶ ∏ M_i ⟶ ∏ N_i` is again a complex. -/
@[stacks 060K "The product `∏ L_i ⟶ ∏ M_i ⟶ ∏ N_i` is a complex (the `zero` field)",
  implicit_reducible, simps]
noncomputable def pi : ShortComplex C where
  X₁ := ∏ᶜ fun i ↦ (S i).X₁
  X₂ := ∏ᶜ fun i ↦ (S i).X₂
  X₃ := ∏ᶜ fun i ↦ (S i).X₃
  f := Limits.Pi.map fun i ↦ (S i).f
  g := Limits.Pi.map fun i ↦ (S i).g
  zero := by ext; simp

/-- The projection `pi S ⟶ S i` of the product short complex onto its `i`-th factor. -/
@[simps]
noncomputable def piπ (i : I) : pi S ⟶ S i where
  τ₁ := Pi.π _ i
  τ₂ := Pi.π _ i
  τ₃ := Pi.π _ i

variable {S} {T : I → ShortComplex C}

/-- The product short complex is functorial: a family of morphisms `S i ⟶ T i` induces
`pi S ⟶ pi T`, with components `Pi.map`. -/
@[simps]
noncomputable def piMap (φ : ∀ i, S i ⟶ T i) : pi S ⟶ pi T where
  τ₁ := Limits.Pi.map fun i ↦ (φ i).τ₁
  τ₂ := Limits.Pi.map fun i ↦ (φ i).τ₂
  τ₃ := Limits.Pi.map fun i ↦ (φ i).τ₃
  comm₁₂ := by dsimp; ext j; simp [Hom.comm₁₂]
  comm₂₃ := by dsimp; ext j; simp [Hom.comm₂₃]

/-- `piMap φ` is compatible with the projections. -/
@[reassoc (attr := simp)]
lemma piMap_comp_piπ (φ : ∀ i, S i ⟶ T i) (i : I) : piMap φ ≫ piπ T i = piπ S i ≫ φ i := by
  ext <;> simp

variable (S)

/-- The product short complex is the image of `discreteFunctor S` under `lim`. -/
@[simps!]
noncomputable def piIsoMapLim : pi S ≅ (discreteFunctor S).map lim :=
  isoMk (Pi.isoLimit (discreteFunctor S).X₁) (Pi.isoLimit (discreteFunctor S).X₂)
    (Pi.isoLimit (discreteFunctor S).X₃) (by dsimp; ext j; simp) (by dsimp; ext j; simp)

/-- Under `piIsoMapLim`, the projection `piπ S i` is the natural transformation `lim.π ⟨i⟩`
applied to `discreteFunctor S`. -/
lemma piIsoMapLim_hom_comp_mapNatTrans_lim_π (i : I) :
    (piIsoMapLim S).hom ≫ (discreteFunctor S).mapNatTrans (lim.π ⟨i⟩) ≫
      (discreteFunctorMapEvaluationIso S i).hom = piπ S i := by
  ext <;> simp

end HasZeroMorphisms

section Abelian

variable {C : Type*} [Category* C] [Abelian C] {I : Type*} (S : I → ShortComplex C)
  [HasProductsOfShape I C] [HasExactLimitsOfShape (Discrete I) C]

/-- The value at `i` of the homology of `discreteFunctor S` is the homology of `S i`. -/
@[simps!]
noncomputable def homologyDiscreteFunctorObjIso (i : I) :
    (discreteFunctor S).homology.obj ⟨i⟩ ≅ (S i).homology :=
  DiagramHomology.componentIso (discreteFunctor S) ⟨i⟩ ≪≫
    homologyMapIso (discreteFunctorMapEvaluationIso S i)

/-- **Exactness of products** (Stacks 060K, general version): when `I`-indexed products are
exact in the abelian category `C`, the homology of the product short complex `pi S` is the
product of the homologies of the `S i`. -/
@[stacks 060K "General version: exact products of short complexes in an abelian category"]
noncomputable def piHomologyIso : (pi S).homology ≅ ∏ᶜ fun i ↦ (S i).homology :=
  homologyMapIso (piIsoMapLim S) ≪≫ mapHomologyIso (discreteFunctor S) lim ≪≫
    (Pi.isoLimit _).symm ≪≫ Pi.mapIso (homologyDiscreteFunctorObjIso S)

/-- `piHomologyIso` followed by the `i`-th projection is the map on homology induced by the
projection `piπ S i`. -/
@[reassoc (attr := simp)]
lemma piHomologyIso_hom_π (i : I) :
    (piHomologyIso S).hom ≫ Pi.π _ i = homologyMap (piπ S i) := by
  rw [← piIsoMapLim_hom_comp_mapNatTrans_lim_π, homologyMap_comp, homologyMap_comp,
    homologyMap_mapNatTrans]
  simp [piHomologyIso, DiagramHomology.componentIso]

/-- `piHomologyIso` is the map into the product induced by the maps on homology of the
projections `piπ S i`. -/
lemma piHomologyIso_hom : (piHomologyIso S).hom = Pi.lift fun i ↦ homologyMap (piπ S i) :=
  Pi.hom_ext _ _ fun i ↦ by simp

/-- The inverse of `piHomologyIso` followed by the map on homology of the projection `piπ S i`
is the `i`-th projection of the product. -/
@[reassoc (attr := simp)]
lemma piHomologyIso_inv_comp_homologyMap (i : I) :
    (piHomologyIso S).inv ≫ homologyMap (piπ S i) = Pi.π _ i := by
  rw [← piHomologyIso_hom_π, Iso.inv_hom_id_assoc]

/-- **Exactness of products** as a universal property: the maps on homology of the projections
`piπ S i` exhibit `(pi S).homology` as the product of the `(S i).homology`. -/
noncomputable def homologyFanIsLimit :
    IsLimit (Fan.mk (pi S).homology fun i ↦ homologyMap (piπ S i)) :=
  IsLimit.ofIsoLimit (productIsProduct fun i ↦ (S i).homology)
    (Cone.ext (piHomologyIso S).symm fun ⟨i⟩ ↦ by simp)

variable {S} {T : I → ShortComplex C}

/-- `piHomologyIso` is natural in the family of short complexes. -/
@[reassoc]
lemma piHomologyIso_hom_naturality (φ : ∀ i, S i ⟶ T i) :
    homologyMap (piMap φ) ≫ (piHomologyIso T).hom =
      (piHomologyIso S).hom ≫ Limits.Pi.map fun i ↦ homologyMap (φ i) :=
  Pi.hom_ext _ _ fun i ↦ by simp [← homologyMap_comp]

end Abelian

end CategoryTheory.ShortComplex
