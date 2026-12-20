/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Equivalence
public import ReasLib.AlgebraicTopology.SimplicialObject.CartesianOver

/-!
# Degeneracy-and-cocycle data for cartesian simplicial objects

Pairs `(V, φ)` consisting of an object over `X _⦋0⦌` and an isomorphism over `X _⦋1⦌`
between the two face pullbacks, together with the degeneracy and `X _⦋2⦌` cocycle laws.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable (X : SimplicialObject C)

set_option backward.privateInPublic true in
/-- Reidentify `Over.pullback` along an equality of base morphisms. -/
private def recodePullback {A B : C} {f g : A ⟶ B} (h : f = g) :
    Over.pullback f ≅ Over.pullback g :=
  CategoryTheory.eqToIso (congrArg (fun t ↦ Over.pullback t) h)

set_option backward.privateInPublic true in
/-- Pullback of an over-object along `X.σ 0 ≫ X.δ 1`, transported to an endomorphism of `V`. -/
def degeneracyPullback {V : Over (X _⦋0⦌)}
    (φ : (Over.pullback (X.δ (1 : Fin 2))).obj V ≅
      (Over.pullback (X.δ (0 : Fin 2))).obj V) :
    V ⟶ V :=
  (Over.pullbackId : Over.pullback (𝟙 (X _⦋0⦌)) ≅ 𝟭 _).inv.app V ≫
    (recodePullback (X.δ_comp_σ_succ (i := 0))).inv.app V ≫
    (Over.pullbackComp (X.σ 0) (X.δ (1 : Fin 2))).hom.app V ≫
    (Over.pullback (X.σ 0)).map φ.hom ≫
    (Over.pullbackComp (X.σ 0) (X.δ (0 : Fin 2))).inv.app V ≫
    (recodePullback (X.δ_comp_σ_self (i := 0))).hom.app V ≫
    (Over.pullbackId : Over.pullback (𝟙 (X _⦋0⦌)) ≅ 𝟭 _).hom.app V

/-- The pullback of `φ` along a 2-face `X.δ i`, as a morphism over `X _⦋2⦌`. -/
def facePullback (i : Fin 3) {V : Over (X _⦋0⦌)}
    (φ : (Over.pullback (X.δ (1 : Fin 2))).obj V ≅
      (Over.pullback (X.δ (0 : Fin 2))).obj V) :
    (Over.pullback (X.δ i ≫ X.δ (1 : Fin 2))).obj V ⟶
      (Over.pullback (X.δ i ≫ X.δ (0 : Fin 2))).obj V :=
  (Over.pullbackComp (X.δ i) (X.δ (1 : Fin 2))).hom.app V ≫
    (Over.pullback (X.δ i)).map φ.hom ≫
    (Over.pullbackComp (X.δ i) (X.δ (0 : Fin 2))).inv.app V

/-- The source of the `X _⦋2⦌` cocycle, namely the pullback of `V` along `X.δ 2 ≫ X.δ 1`. -/
abbrev cocycleSource (V : Over (X _⦋0⦌)) : Over (X _⦋2⦌) :=
  (Over.pullback (X.δ (2 : Fin 3) ≫ X.δ (1 : Fin 2))).obj V

/-- The target of the `X _⦋2⦌` cocycle, namely the pullback of `V` along `X.δ 1 ≫ X.δ 0`. -/
abbrev cocycleTarget (V : Over (X _⦋0⦌)) : Over (X _⦋2⦌) :=
  (Over.pullback (X.δ (1 : Fin 3) ≫ X.δ (0 : Fin 2))).obj V

set_option backward.privateInPublic true in
/-- `(X.δ 1)*φ` transported to a morphism `cocycleSource V ⟶ cocycleTarget V`. -/
def cocycleLeft {V : Over (X _⦋0⦌)}
    (φ : (Over.pullback (X.δ (1 : Fin 2))).obj V ≅
      (Over.pullback (X.δ (0 : Fin 2))).obj V) :
    cocycleSource X V ⟶ cocycleTarget X V :=
  (recodePullback (X.δ_comp_δ_self (i := (1 : Fin 2))).symm).hom.app V ≫
    facePullback X 1 φ

set_option backward.privateInPublic true in
/-- `(X.δ 0)*φ ∘ (X.δ 2)*φ` transported to a morphism `cocycleSource V ⟶ cocycleTarget V`. -/
def cocycleRight {V : Over (X _⦋0⦌)}
    (φ : (Over.pullback (X.δ (1 : Fin 2))).obj V ≅
      (Over.pullback (X.δ (0 : Fin 2))).obj V) :
    cocycleSource X V ⟶ cocycleTarget X V :=
  facePullback X 2 φ ≫
    (recodePullback
      (X.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _))).hom.app V ≫
    facePullback X 0 φ ≫
    (recodePullback
      (X.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl).symm).hom.app V

/-- Degree-zero objects with a face-pullback isomorphism satisfying degeneracy and cocycle. -/
def CartesianDatum :=
  { datum : (V : Over (X _⦋0⦌)) ×
      ((Over.pullback (X.δ (1 : Fin 2))).obj V ≅
        (Over.pullback (X.δ (0 : Fin 2))).obj V) //
    degeneracyPullback X datum.2 = 𝟙 datum.1 ∧
      cocycleLeft X datum.2 = cocycleRight X datum.2 }

namespace CartesianDatum

variable {X}

/-- The underlying object over degree zero of a descent datum. -/
def schemeOver (D : CartesianDatum X) : Over (X _⦋0⦌) := D.val.1

/-- The isomorphism from the first-face pullback to the zeroth-face pullback. -/
def iso (D : CartesianDatum X) :
    (Over.pullback (X.δ (1 : Fin 2))).obj D.schemeOver ≅
      (Over.pullback (X.δ (0 : Fin 2))).obj D.schemeOver := D.val.2

/-- The face comparison restricts to the identity along the zeroth degeneracy. -/
def degeneracy (D : CartesianDatum X) :
    degeneracyPullback X D.iso = 𝟙 D.schemeOver := D.property.1

/-- The face comparison satisfies the degree-two cocycle equation. -/
def cocycle (D : CartesianDatum X) :
    cocycleLeft X D.iso = cocycleRight X D.iso := D.property.2

/-- Construct descent data from an object, a face isomorphism and its two laws. -/
def ofPullbackIso (V : Over (X _⦋0⦌))
    (e : (Over.pullback (X.δ (1 : Fin 2))).obj V ≅
      (Over.pullback (X.δ (0 : Fin 2))).obj V)
    (hdeg : degeneracyPullback X e = 𝟙 V)
    (hcyc : cocycleLeft X e = cocycleRight X e) : CartesianDatum X :=
  ⟨⟨V, e⟩, hdeg, hcyc⟩

/-- Morphisms of descent data are over-maps commuting with the face isomorphisms. -/
def Hom (D E : CartesianDatum X) :=
  { left : D.schemeOver ⟶ E.schemeOver //
    (Over.pullback (X.δ (1 : Fin 2))).map left ≫ E.iso.hom =
      D.iso.hom ≫ (Over.pullback (X.δ (0 : Fin 2))).map left }

/-- The underlying over-map of a morphism of descent data. -/
def Hom.left {D E : CartesianDatum X} (f : Hom D E) :
    D.schemeOver ⟶ E.schemeOver := f.val

/-- The underlying over-map commutes with the face isomorphisms. -/
def Hom.comm {D E : CartesianDatum X} (f : Hom D E) :
    (Over.pullback (X.δ (1 : Fin 2))).map f.left ≫ E.iso.hom =
      D.iso.hom ≫ (Over.pullback (X.δ (0 : Fin 2))).map f.left := f.property

/-- Construct a morphism of descent data from a compatible over-map. -/
def homMk {D E : CartesianDatum X} (left : D.schemeOver ⟶ E.schemeOver)
    (comm : (Over.pullback (X.δ (1 : Fin 2))).map left ≫ E.iso.hom =
      D.iso.hom ≫ (Over.pullback (X.δ (0 : Fin 2))).map left) : Hom D E :=
  ⟨left, comm⟩

/-- The last-vertex operator `X(τ^n_n) : X.obj (op n) ⟶ X _⦋0⦌`. -/
def vertexMap (n : SimplexCategory) : X.obj (op n) ⟶ X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ n (Fin.last n.len)).op

/-- The edge operator `X(τ^m_{β(n)m}) : X.obj (op m) ⟶ X _⦋1⦌`. -/
def edgeMap {n m : SimplexCategory} (β : n ⟶ m) : X.obj (op m) ⟶ X _⦋1⦌ :=
  X.map (SimplexCategory.mkOfLe (β.toOrderHom (Fin.last n.len)) (Fin.last m.len)
      (Fin.le_last _)).op

/-- The reconstructed degree-`n` object `X_n ×_{X(τ^n_n)} V`. -/
abbrev objAt (D : CartesianDatum X) (n : SimplexCategoryᵒᵖ) : C :=
  pullback (vertexMap n.unop) D.schemeOver.hom

end CartesianDatum

end CategoryTheory.SimplicialObject
