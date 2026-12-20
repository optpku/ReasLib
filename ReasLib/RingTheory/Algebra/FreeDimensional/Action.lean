/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Action
public import Mathlib.LinearAlgebra.BilinearMap
public import ReasLib.RingTheory.Algebra.FreeDimensional.UnitFixing
public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Action groupoid of unit-fixing automorphisms on free algebras

Conjugation of bilinear multiplication defines a right action of `glFixOne R d`,
realized as a left action of the opposite group. Algebra arrows retain their
ordinary matrix coordinates and contravariant multiplication intertwiners.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Opposite AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

namespace FreeDimAlgebra

variable {R : Type u} [CommRing R] {d : ℕ} [NeZero d]

private theorem eq_of_mul_eq {m m' : FreeDimAlgebra R d} (h : mul m = mul m') :
    m = m' := by
  unfold mul at h
  cases m
  cases m'
  cases h
  rfl

private theorem conjugate_laws (g : glFixOne R d) (m : FreeDimAlgebra R d) :
    let b := ((mul m).compl₁₂ g.val.val g.val.val).compr₂ g.val.inv
    (∀ x y z, b (b x y) z = b x (b y z)) ∧
    (∀ x y, b x y = b y x) ∧ (∀ x, b (one R d) x = x) := by
  have hcancel (x : Fin d → R) : g.val.val (g.val.inv x) = x :=
    g.val.toLinearEquiv.apply_symm_apply x
  have hunit : g.val.val (one R d) = one R d := g.property
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    change g.val.inv (mul m (g.val.val (g.val.inv
      (mul m (g.val.val x) (g.val.val y)))) (g.val.val z)) =
        g.val.inv (mul m (g.val.val x) (g.val.val (g.val.inv
          (mul m (g.val.val y) (g.val.val z)))))
    rw [hcancel, hcancel, mul_assoc m]
  · intro x y
    change g.val.inv (mul m (g.val.val x) (g.val.val y)) =
      g.val.inv (mul m (g.val.val y) (g.val.val x))
    rw [mul_comm m]
  · intro x
    change g.val.inv (mul m (g.val.val (one R d)) (g.val.val x)) = x
    rw [hunit, one_mul m]
    exact g.val.toLinearEquiv.symm_apply_apply x

/-- Conjugation of a free `d`-dimensional algebra by a unit-fixing automorphism:
the multiplication of `conjugate g m` is `g⁻¹ ∘ m.mul ∘ (g ⊗ g)`. -/
def conjugate (g : glFixOne R d) (m : FreeDimAlgebra R d) : FreeDimAlgebra R d :=
  FreeDimAlgebra.ofMul (((mul m).compl₁₂ g.val.val g.val.val).compr₂ g.val.inv)
    (conjugate_laws g m).1 (conjugate_laws g m).2.1 (conjugate_laws g m).2.2

/-- The multiplication of `conjugate g m` is `g⁻¹ ∘ m.mul ∘ (g ⊗ g)`. -/
theorem conjugate_mul (g : glFixOne R d) (m : FreeDimAlgebra R d) (x y : Fin d → R) :
    mul (conjugate g m) x y = g.val.inv (mul m (g.val.val x) (g.val.val y)) :=
  by rfl

private theorem conjugate_action_laws :
    (∀ m : FreeDimAlgebra R d, conjugate 1 m = m) ∧
    (∀ (g h : glFixOne R d) (m : FreeDimAlgebra R d),
      conjugate (g * h) m = conjugate h (conjugate g m)) := by
  constructor
  · intro m
    apply eq_of_mul_eq
    apply LinearMap.ext₂
    intro x y
    rfl
  · intro g h m
    apply eq_of_mul_eq
    apply LinearMap.ext₂
    intro x y
    rfl

/-- The opposite group acts by `g • m = g.unop⁻¹ ∘ m ∘ (g.unop ⊗ g.unop)`. -/
instance instMulActionFreeDimAlgebra : MulAction (glFixOne R d)ᵐᵒᵖ (FreeDimAlgebra R d) where
  smul g m := conjugate g.unop m
  one_smul := conjugate_action_laws.1
  mul_smul g h m := conjugate_action_laws.2 h.unop g.unop m

/-- The action of `g` on `m` is conjugation of multiplication. -/
theorem smul_def (g : glFixOne R d) (m : FreeDimAlgebra R d) :
    MulOpposite.op g • m = conjugate g m := by rfl

end FreeDimAlgebra

namespace FA

private theorem hom_eq_of_equiv_eq {R : Type u} [CommRing R] {d : ℕ} [NeZero d]
    {m m' : FreeDimAlgebra R d} {φ ψ : m ⟶ m'}
    (h : FreeDimAlgebra.Hom.equiv φ = FreeDimAlgebra.Hom.equiv ψ) : φ = ψ := by
  unfold FreeDimAlgebra.Hom.equiv at h
  cases φ
  cases ψ
  cases h
  rfl

private theorem toAction_map_property {R : Type u} [CommRing R] {d : ℕ} [NeZero d]
    {m m' : FreeDimAlgebra R d} (φ : m ⟶ m') :
    FreeDimAlgebra.conjugate ⟨FreeDimAlgebra.Hom.equiv φ, FreeDimAlgebra.Hom.map_one φ⟩ m = m' := by
  apply FreeDimAlgebra.eq_of_mul_eq
  apply LinearMap.ext₂
  intro x y
  rw [FreeDimAlgebra.conjugate_mul, FreeDimAlgebra.Hom.map_mul φ]
  exact (FreeDimAlgebra.Hom.equiv φ).toLinearEquiv.symm_apply_apply _

private theorem toAction_laws (R : Type u) [CommRing R] (d : ℕ) [NeZero d] :
    let objMap : FreeDimAlgebra R d →
        ActionCategory (glFixOne R d)ᵐᵒᵖ (FreeDimAlgebra R d) := fun m ↦ m
    let arrowMap : ∀ {m m' : FreeDimAlgebra R d}, (m ⟶ m') →
        (objMap m ⟶ objMap m') :=
      fun φ ↦ ⟨MulOpposite.op ⟨FreeDimAlgebra.Hom.equiv φ, FreeDimAlgebra.Hom.map_one φ⟩,
        toAction_map_property φ⟩
    (∀ m, arrowMap (𝟙 m) = 𝟙 (objMap m)) ∧
    (∀ (m₁ m₂ m₃ : FreeDimAlgebra R d) (φ : m₁ ⟶ m₂) (ψ : m₂ ⟶ m₃),
      arrowMap (φ ≫ ψ) = arrowMap φ ≫ arrowMap ψ) := by
  dsimp only
  constructor
  · intro m
    apply Functor.Elements.hom_ext
    rfl
  · intro m₁ m₂ m₃ φ ψ
    apply Functor.Elements.hom_ext
    rfl

/-- The fibre functor sending a free `d`-dimensional algebra to the corresponding
object of the action groupoid. -/
def toAction (R : Type u) [CommRing R] (d : ℕ) [NeZero d] :
    FreeDimAlgebra R d ⥤ ActionCategory (glFixOne R d)ᵐᵒᵖ (FreeDimAlgebra R d) where
  obj m := (m : ActionCategory (glFixOne R d)ᵐᵒᵖ (FreeDimAlgebra R d))
  map φ := ⟨MulOpposite.op ⟨FreeDimAlgebra.Hom.equiv φ, FreeDimAlgebra.Hom.map_one φ⟩,
    toAction_map_property φ⟩
  map_id := (toAction_laws R d).1
  map_comp := (toAction_laws R d).2 _ _ _

/-- `toAction` is the identity on the underlying free algebras. -/
theorem toAction_obj {R : Type u} [CommRing R] {d : ℕ} [NeZero d]
    (m : FreeDimAlgebra R d) :
    ActionCategory.back ((toAction R d).obj m) = m := by rfl

private theorem fromAction_map_property {R : Type u} [CommRing R] {d : ℕ} [NeZero d]
    {m m' : ActionCategory (glFixOne R d)ᵐᵒᵖ (FreeDimAlgebra R d)} (f : m ⟶ m') :
    ∀ x y, FreeDimAlgebra.mul (ActionCategory.back m) ((MulOpposite.unop f.hom).val.val x)
      ((MulOpposite.unop f.hom).val.val y) =
      (MulOpposite.unop f.hom).val.val (FreeDimAlgebra.mul (ActionCategory.back m') x y) := by
  intro x y
  let g := MulOpposite.unop f.hom
  have h : FreeDimAlgebra.conjugate g (ActionCategory.back m) =
      ActionCategory.back m' := f.map_val
  have hmul := congrArg (fun a : FreeDimAlgebra R d ↦ FreeDimAlgebra.mul a x y) h
  rw [FreeDimAlgebra.conjugate_mul] at hmul
  calc
    FreeDimAlgebra.mul (ActionCategory.back m) (g.val.val x) (g.val.val y) =
        g.val.val (g.val.inv
          (FreeDimAlgebra.mul (ActionCategory.back m) (g.val.val x) (g.val.val y))) :=
      (g.val.toLinearEquiv.apply_symm_apply _).symm
    _ = g.val.val (FreeDimAlgebra.mul (ActionCategory.back m') x y) :=
      congrArg g.val.val hmul

private theorem fromAction_laws (R : Type u) [CommRing R] (d : ℕ) [NeZero d] :
    let arrowMap : ∀ {m m' : ActionCategory (glFixOne R d)ᵐᵒᵖ (FreeDimAlgebra R d)},
        (m ⟶ m') → (ActionCategory.back m ⟶ ActionCategory.back m') :=
      fun f ↦ FreeDimAlgebra.Hom.of (MulOpposite.unop f.hom).val
        (MulOpposite.unop f.hom).property (fromAction_map_property f)
    (∀ m, arrowMap (𝟙 m) = 𝟙 (ActionCategory.back m)) ∧
    (∀ (m₁ m₂ m₃ : ActionCategory (glFixOne R d)ᵐᵒᵖ (FreeDimAlgebra R d))
      (φ : m₁ ⟶ m₂) (ψ : m₂ ⟶ m₃),
      arrowMap (φ ≫ ψ) = arrowMap φ ≫ arrowMap ψ) := by
  dsimp only
  constructor
  · intro m
    apply hom_eq_of_equiv_eq
    rfl
  · intro m₁ m₂ m₃ φ ψ
    apply hom_eq_of_equiv_eq
    rfl

/-- The inverse fibre functor, recovering a free `d`-dimensional algebra from an
object of the action groupoid. -/
def fromAction (R : Type u) [CommRing R] (d : ℕ) [NeZero d] :
    ActionCategory (glFixOne R d)ᵐᵒᵖ (FreeDimAlgebra R d) ⥤ FreeDimAlgebra R d where
  obj := ActionCategory.back
  map f := FreeDimAlgebra.Hom.of (MulOpposite.unop f.hom).val
    (MulOpposite.unop f.hom).property (fromAction_map_property f)
  map_id := (fromAction_laws R d).1
  map_comp := (fromAction_laws R d).2 _ _ _

/-- `fromAction` is `ActionCategory.back` on objects. -/
theorem fromAction_obj {R : Type u} [CommRing R] {d : ℕ} [NeZero d]
    (m : ActionCategory (glFixOne R d)ᵐᵒᵖ (FreeDimAlgebra R d)) :
    (fromAction R d).obj m = ActionCategory.back m := by rfl

private theorem homEquiv_laws {R : Type u} [CommRing R] {d : ℕ} [NeZero d]
    (m m' : FreeDimAlgebra R d) :
    let forward : (m ⟶ m') → {g : glFixOne R d // FreeDimAlgebra.conjugate g m = m'} :=
      fun φ ↦ ⟨⟨FreeDimAlgebra.Hom.equiv φ, FreeDimAlgebra.Hom.map_one φ⟩, toAction_map_property φ⟩
    let backward : {g : glFixOne R d // FreeDimAlgebra.conjugate g m = m'} → (m ⟶ m') :=
      fun g ↦ FreeDimAlgebra.Hom.of g.1.val g.1.property
        (fromAction_map_property (m := (m : ActionCategory (glFixOne R d)ᵐᵒᵖ
          (FreeDimAlgebra R d))) (m' := (m' : ActionCategory (glFixOne R d)ᵐᵒᵖ
          (FreeDimAlgebra R d))) ⟨MulOpposite.op g.1, g.property⟩)
    Function.LeftInverse backward forward ∧ Function.RightInverse backward forward := by
  dsimp only
  constructor
  · intro φ
    apply hom_eq_of_equiv_eq
    rfl
  · intro g
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- An algebra arrow is encoded by its unit-fixing automorphism and target equation. -/
def homEquiv {R : Type u} [CommRing R] {d : ℕ} [NeZero d] (m m' : FreeDimAlgebra R d) :
    (m ⟶ m') ≃ {g : glFixOne R d // FreeDimAlgebra.conjugate g m = m'} where
  toFun φ := ⟨⟨FreeDimAlgebra.Hom.equiv φ, FreeDimAlgebra.Hom.map_one φ⟩, toAction_map_property φ⟩
  invFun g := FreeDimAlgebra.Hom.of g.1.val g.1.property
    (fromAction_map_property (m := (m : ActionCategory (glFixOne R d)ᵐᵒᵖ
      (FreeDimAlgebra R d))) (m' := (m' : ActionCategory (glFixOne R d)ᵐᵒᵖ
      (FreeDimAlgebra R d))) ⟨MulOpposite.op g.1, g.property⟩)
  left_inv := (homEquiv_laws m m').1
  right_inv := (homEquiv_laws m m').2

/-- The equivalence label of an algebra arrow is its underlying automorphism. -/
theorem homEquiv_apply {R : Type u} [CommRing R] {d : ℕ} [NeZero d]
    {m m' : FreeDimAlgebra R d} (φ : m ⟶ m') :
    (homEquiv m m' φ).1.val = FreeDimAlgebra.Hom.equiv φ := rfl

private theorem arrowEquiv_laws (R : Type u) [CommRing R] (d : ℕ) [NeZero d] :
    let forward : glFixOne R d × FreeDimAlgebra R d →
        (Σ m : FreeDimAlgebra R d, Σ m' : FreeDimAlgebra R d, m ⟶ m') :=
      fun p ↦ ⟨p.2, FreeDimAlgebra.conjugate p.1 p.2,
        (homEquiv p.2 (FreeDimAlgebra.conjugate p.1 p.2)).symm ⟨p.1, rfl⟩⟩
    let backward : (Σ m : FreeDimAlgebra R d, Σ m' : FreeDimAlgebra R d, m ⟶ m') →
        glFixOne R d × FreeDimAlgebra R d :=
      fun p ↦ ⟨(homEquiv p.1 p.2.1) p.2.2, p.1⟩
    Function.LeftInverse backward forward ∧ Function.RightInverse backward forward := by
  dsimp only
  constructor
  · rintro ⟨g, m⟩
    apply Prod.ext
    · exact congrArg Subtype.val
        ((homEquiv m (FreeDimAlgebra.conjugate g m)).apply_symm_apply ⟨g, rfl⟩)
    · rfl
  · rintro ⟨m, m', φ⟩
    obtain ⟨⟨g, h⟩, rfl⟩ := (homEquiv m m').symm.surjective φ
    subst m'
    exact congrArg
      (fun k : glFixOne R d ↦
        (⟨m, FreeDimAlgebra.conjugate k m,
          (homEquiv m (FreeDimAlgebra.conjugate k m)).symm ⟨k, rfl⟩⟩ :
          Σ a : FreeDimAlgebra R d, Σ b : FreeDimAlgebra R d, a ⟶ b))
      (congrArg Subtype.val
        ((homEquiv m (FreeDimAlgebra.conjugate g m)).apply_symm_apply ⟨g, rfl⟩))

/-- The total arrow equivalence records a unit-fixing label and source object. -/
def arrowEquiv (R : Type u) [CommRing R] (d : ℕ) [NeZero d] :
    glFixOne R d × FreeDimAlgebra R d ≃
      (Σ m : FreeDimAlgebra R d, Σ m' : FreeDimAlgebra R d, m ⟶ m') where
  toFun p := ⟨p.2, FreeDimAlgebra.conjugate p.1 p.2,
    (homEquiv p.2 (FreeDimAlgebra.conjugate p.1 p.2)).symm ⟨p.1, rfl⟩⟩
  invFun p := ⟨(homEquiv p.1 p.2.1) p.2.2, p.1⟩
  left_inv := (arrowEquiv_laws R d).1
  right_inv := (arrowEquiv_laws R d).2

/-- The source of the arrow coordinate is the second component. -/
theorem arrowEquiv_source {R : Type u} [CommRing R] {d : ℕ} [NeZero d]
    (g : glFixOne R d) (m : FreeDimAlgebra R d) :
    (arrowEquiv R d (g, m)).1 = m := by rfl

/-- The target of the arrow coordinate is the conjugated algebra. -/
theorem arrowEquiv_target {R : Type u} [CommRing R] {d : ℕ} [NeZero d]
    (g : glFixOne R d) (m : FreeDimAlgebra R d) :
    (arrowEquiv R d (g, m)).2.1 = FreeDimAlgebra.conjugate g m := by rfl

/-- Underlying automorphisms multiply in the order induced by arrow composition. -/
theorem homEquiv_comp {R : Type u} [CommRing R] {d : ℕ} [NeZero d]
    {m₁ m₂ m₃ : FreeDimAlgebra R d} (φ : m₁ ⟶ m₂) (ψ : m₂ ⟶ m₃) :
    (homEquiv m₁ m₃ (φ ≫ ψ)).val =
      (homEquiv m₁ m₂ φ).val * (homEquiv m₂ m₃ ψ).val := by
  apply Subtype.ext
  exact FreeDimAlgebra.Hom.comp_equiv φ ψ

end FA

end AlgebraicGeometry
