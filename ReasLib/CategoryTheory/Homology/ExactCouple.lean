/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Homology/ExactCouple.lean
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Homology.SpectralSequence.OfNat

/-! # Exact couples and the page functor -/

@[expose] public section

namespace CategoryTheory

open Limits Category Preadditive

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- An exact couple `(A, E, α, f, g)` in an abelian category: `Ker α = Im f`, `Ker f = Im g`
and `Ker g = Im α`. The endomorphism is typed as `α : End A` so that `α ^ n` is the `n`-fold
composite of `α`. -/
@[stacks 011Q "(1) exact couple: `Ker α = Im f`, `Ker f = Im g`, `Ker g = Im α`"]
structure ExactCouple (C : Type*) [Category* C] [HasZeroMorphisms C] where
  /-- The object `A` of the exact couple. -/
  A : C
  /-- The object `E` of the exact couple. -/
  E : C
  /-- The endomorphism `α : A → A`, as an element of the monoid `End A`. -/
  α : End A
  /-- The morphism `f : E → A`. -/
  f : E ⟶ A
  /-- The morphism `g : A → E`. -/
  g : A ⟶ E
  /-- `g ∘ α = 0`. -/
  α_g : α.asHom ≫ g = 0 := by cat_disch
  /-- `f ∘ g = 0`. -/
  g_f : g ≫ f = 0 := by cat_disch
  /-- `α ∘ f = 0`. -/
  f_α : f ≫ α.asHom = 0 := by cat_disch
  /-- Exactness at the target of `α`: `Ker g = Im α`. -/
  exact_α : (ShortComplex.mk α.asHom g α_g).Exact
  /-- Exactness at `E`: `Ker f = Im g`. -/
  exact_g : (ShortComplex.mk g f g_f).Exact
  /-- Exactness at the source of `α`: `Ker α = Im f`. -/
  exact_f : (ShortComplex.mk f α.asHom f_α).Exact

namespace ExactCouple

attribute [reassoc (attr := simp)] α_g g_f f_α

/-- A morphism of exact couples `t = (t_A, t_E) : X ⟶ Y`: a pair of morphisms commuting with
`α`, `f` and `g`. -/
@[stacks 011Q "(2) morphism `t = (t_A, t_E)` commuting with `α`, `f`, `g`", ext]
structure Hom (X Y : ExactCouple C) where
  /-- The component `t_A : X.A ⟶ Y.A`. -/
  tA : X.A ⟶ Y.A
  /-- The component `t_E : X.E ⟶ Y.E`. -/
  tE : X.E ⟶ Y.E
  /-- `t_A` commutes with `α`. -/
  comm_α : X.α.asHom ≫ tA = tA ≫ Y.α.asHom := by cat_disch
  /-- `t` commutes with `f`. -/
  comm_f : X.f ≫ tA = tE ≫ Y.f := by cat_disch
  /-- `t` commutes with `g`. -/
  comm_g : X.g ≫ tE = tA ≫ Y.g := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm_α Hom.comm_f Hom.comm_g

/-- Exact couples in `C` form a category, with `ExactCouple.Hom` as morphisms and componentwise
identities and composition. -/
@[simps id_tA id_tE comp_tA comp_tE]
instance : Category (ExactCouple C) where
  Hom := Hom
  id _ := { tA := 𝟙 _, tE := 𝟙 _ }
  comp φ ψ := { tA := φ.tA ≫ ψ.tA, tE := φ.tE ≫ ψ.tE }

/-- Two morphisms of exact couples agreeing on both components are equal. -/
@[ext]
lemma hom_ext {X Y : ExactCouple C} {φ ψ : X ⟶ Y} (hA : φ.tA = ψ.tA) (hE : φ.tE = ψ.tE) :
    φ = ψ :=
  Hom.ext hA hE

variable (X : ExactCouple C)

/-- `α^{n+1} = α ≫ α^n`: the monoid power on `End A` as a composition. -/
lemma pow_succ_eq (n : ℕ) : (X.α ^ (n + 1)).asHom = X.α.asHom ≫ (X.α ^ n).asHom := by
  rw [pow_succ, End.mul_asHom]

/-- `α^{n+1} = α^n ≫ α`: the monoid power on `End A` as a composition. -/
lemma pow_succ_eq' (n : ℕ) : (X.α ^ (n + 1)).asHom = (X.α ^ n).asHom ≫ X.α.asHom := by
  rw [pow_succ', End.mul_asHom]

/-- `α^0 = 𝟙 A`. -/
lemma pow_zero_eq : (X.α ^ 0).asHom = 𝟙 X.A := by
  rw [pow_zero, End.one_asHom]

/-- The differential `d = g ∘ f : E ⟶ E` of an exact couple (in Lean's order, `f ≫ g`). -/
@[stacks 011Q "exact-couple page differential"]
def d : X.E ⟶ X.E := X.f ≫ X.g

/-- Unfolding lemma for the differential: `d = f ≫ g`. -/
lemma d_def : X.d = X.f ≫ X.g := by
  unfold d; rfl

/-- `d ∘ d = 0`, since `f ∘ g = 0`. -/
@[stacks 011Q "square of the page differential",
  stacks 011R "`d ∘ d = 0` for `d = g ∘ f`", reassoc (attr := simp)]
lemma d_comp_d : X.d ≫ X.d = 0 := by
  rw [d_def, assoc, X.g_f_assoc, zero_comp, comp_zero]

/-- `d ∘ g = 0`. -/
@[reassoc (attr := simp)]
lemma g_d : X.g ≫ X.d = 0 := by
  rw [d_def, X.g_f_assoc, zero_comp]

/-- `f ∘ d = 0`. -/
@[reassoc (attr := simp)]
lemma d_f : X.d ≫ X.f = 0 := by
  rw [d_def, assoc, X.g_f, comp_zero]

/-- The differential short complex of the exact couple. -/
@[stacks 011Q "page differential short complex"]
abbrev dComplex : ShortComplex C := ShortComplex.mk X.d X.d X.d_comp_d

/-- The first map of `X.dComplex` is `d`. -/
@[simp] lemma dComplex_f : X.dComplex.f = X.d := rfl

/-- The second map of `X.dComplex` is `d`. -/
@[simp] lemma dComplex_g : X.dComplex.g = X.d := rfl

section Hom

variable {X} {Y : ExactCouple C} (t : X ⟶ Y)

/-- A morphism of exact couples commutes with the differentials `d`. -/
@[reassoc (attr := simp)]
lemma Hom.comm_d : X.d ≫ t.tE = t.tE ≫ Y.d := by
  rw [d_def, d_def, assoc, t.comm_g, t.comm_f_assoc]

/-- `t_E` as a morphism of short complexes `X.dComplex ⟶ Y.dComplex`. -/
@[stacks 011Q "map of the page short complexes", simps]
def Hom.dHom : X.dComplex ⟶ Y.dComplex where
  τ₁ := t.tE
  τ₂ := t.tE
  τ₃ := t.tE
  comm₁₂ := t.comm_d.symm
  comm₂₃ := t.comm_d.symm

/-- `dHom` of the identity is the identity. -/
lemma Hom.dHom_id (X : ExactCouple C) : Hom.dHom (𝟙 X) = 𝟙 X.dComplex :=
  ShortComplex.hom_ext _ _ (by simp) (by simp) (by simp)

/-- `dHom` is compatible with composition. -/
lemma Hom.dHom_comp {Z : ExactCouple C} (s : Y ⟶ Z) : Hom.dHom (t ≫ s) = t.dHom ≫ s.dHom :=
  ShortComplex.hom_ext _ _ (by simp) (by simp) (by simp)

end Hom

/-- The page functor sends a couple to its square-zero differential on `E`. -/
@[stacks 011Q "page functor", simps]
def pageFunctor (C : Type*) [Category* C] [HasZeroMorphisms C] :
    ExactCouple C ⥤ HomologicalComplex C (ComplexShape.refl Unit) where
  obj Y := SpectralSequence.Ungraded.ofEndo Y.E Y.d Y.d_comp_d
  map t := { f := fun _ ↦ t.tE, comm' := fun _ _ _ ↦ t.comm_d.symm }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

end ExactCouple
end CategoryTheory
