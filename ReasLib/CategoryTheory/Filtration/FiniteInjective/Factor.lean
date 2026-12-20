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

public import ReasLib.CategoryTheory.Filtration.FiniteInjective
public import ReasLib.CategoryTheory.Filtration.Strict
public import ReasLib.CategoryTheory.Filtration.Functors
public import Mathlib.CategoryTheory.Abelian.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.CrossRefAttribute

/-!
# Extension across Strict Monomorphisms

Maps to finite filtered-injective objects extend across strict monomorphisms. This is the
filtered analogue of `Injective.factors`, with the finite filtration retained as part of the
source mathematics.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe v u

namespace CategoryTheory.FilteredObject.Finite.FilteredInjective

variable {C : Type u} [_root_.CategoryTheory.Category.{v} C] [Abelian C]

/-! The primitive extension below uses only a supplied ambient `Injective` instance.
It tests monomorphy itself: an admitted `Mono` proof is never passed to a choice. Similarly,
the total cokernel descent tests its zero-composite condition itself. The finite recursion
stores actual extension functions, rather than reconstructing an injectivity certificate and
choosing a new function from that certificate. -/

omit [Abelian C] in
/-- The existence certificate used by `ambientExtension`. It uses only the supplied
injectivity and monomorphy assumptions, with no deferred proof. -/
theorem ambientExtension_exists {J X Y : C} [Injective J] (f : X ⟶ J) (u : X ⟶ Y)
    (hu : Mono u) : ∃ g : Y ⟶ J, u ≫ g = f :=
  @Injective.factors C _ J _ X Y f u hu

/-- A total version of ambient injective extension. For a nonmonomorphism it returns zero.
The choice in the monomorphic branch uses its own branch hypothesis and the input injectivity;
no caller-supplied proof, in particular no admitted monomorphy proof, is consumed by choice. -/
def ambientExtension {J X Y : C} [Injective J] (f : X ⟶ J) (u : X ⟶ Y) : Y ⟶ J := by
  classical
  exact if hu : Mono u then (ambientExtension_exists f u hu).choose else 0

/-- On monomorphisms the total ambient extension restricts to the original map. -/
theorem ambientExtension_fac {J X Y : C} [Injective J] (f : X ⟶ J) (u : X ⟶ Y)
    [Mono u] : u ≫ ambientExtension f u = f := by
  classical
  rw [ambientExtension, dite_eq_left (inferInstance : Mono u)]
  exact (ambientExtension_exists f u inferInstance).choose_spec

/-- Cokernel descent as a total map on ambient morphisms. The incompatible case is zero.
Its data do not take a proof of the zero-composite condition as an argument. -/
def cokernelDescOrZero {X Y Z : C} (u : X ⟶ Y) (f : Y ⟶ Z) : cokernel u ⟶ Z := by
  classical
  exact if h : u ≫ f = 0 then cokernel.desc u f h else 0

/-- The total descent agrees with the specified cokernel descent on compatible inputs. -/
theorem cokernelDescOrZero_eq {X Y Z : C} (u : X ⟶ Y) (f : Y ⟶ Z)
    (h : u ≫ f = 0) : cokernelDescOrZero u f = cokernel.desc u f h := by
  classical
  rw [cokernelDescOrZero, dite_eq_left h]

/-- A total quotient map built from the underlying ambient map. This avoids choosing stage
maps from the filtration-preservation laws of recursively constructed filtered morphisms. -/
def quotientMapHom (A B : FilteredObject C ℤᵒᵖ) (u : A.X ⟶ B.X) (p : ℤ) :
    (FilteredObject.quot (op p)).obj A ⟶ (FilteredObject.quot (op p)).obj B :=
  cokernelDescOrZero (A.filtration.ι.app (op p))
    (u ≫ cokernel.π (B.filtration.ι.app (op p)))

/-- Preservation of the original filtration by a map into a filtration stage. -/
def StagePreserving (I A : FilteredObject C ℤᵒᵖ) (p : ℤ) (f : A.X ⟶ I.filtration.obj (op p)) : Prop :=
  ∀ q : ℤ, (I.subobject (op q)).Factors
    (A.filtration.ι.app (op q) ≫ f ≫ I.filtration.ι.app (op p))

/-- Data of one stage of the finite recursion. Both ambient and filtered extension functions
are stored directly. Their laws are proved separately, and no injectivity/existence certificate
is stored or used as a source of data at the next step. -/
structure StageExtension (I : FilteredObject C ℤᵒᵖ) (p : ℤ) where
  /-- Total ambient extension into this stage. -/
  ambient {X Y : C} (f : X ⟶ I.filtration.obj (op p)) (u : X ⟶ Y) : Y ⟶ I.filtration.obj (op p)
  /-- Total filtered extension into this stage, before bundling preservation. -/
  filtered (A B : FilteredObject C ℤᵒᵖ) (f : A.X ⟶ I.filtration.obj (op p)) (u : A.X ⟶ B.X) :
    B.X ⟶ I.filtration.obj (op p)

namespace StageExtension

/-- The recursion starts at the zero stage with two literal zero functions. No existence
certificate, including a zero-object injectivity certificate, is selected from. -/
def zero (I : FilteredObject C ℤᵒᵖ) (p : ℤ) : StageExtension I p where
  ambient := fun _ _ ↦ 0
  filtered := fun _ _ _ _ ↦ 0

/-- The retraction is an evaluation of the already stored ambient extension function. -/
def retraction {I : FilteredObject C ℤᵒᵖ} (p : ℤ) (S : StageExtension I (p + 1)) :
    I.filtration.obj (op p) ⟶ I.filtration.obj (op (p + 1)) :=
  S.ambient (𝟙 _) (I.filtration.step (FilteredObject.succHom p))

/-- The complementary graded section is the total cokernel descent of `1 - r i`.
Its formula uses no inverse or splitting-existence certificate. -/
def section_ {I : FilteredObject C ℤᵒᵖ} (p : ℤ) (S : StageExtension I (p + 1)) :
    (FilteredObject.gr p).obj I ⟶ I.filtration.obj (op p) :=
  cokernelDescOrZero (I.filtration.step (FilteredObject.succHom p)) (𝟙 _ - retraction p S ≫ I.filtration.step (FilteredObject.succHom p))

/-- The graded part is extended on the quotient by the next source stage. The only
injectivity consumed here is the input object's original graded-piece injectivity. -/
def gradedExtension {I : FilteredObject C ℤᵒᵖ} [FilteredObject.IsFilteredInjective I]
    (A B : FilteredObject C ℤᵒᵖ) (p : ℤ) (f : A.X ⟶ I.filtration.obj (op p)) (u : A.X ⟶ B.X) :
    B.X ⟶ (FilteredObject.gr p).obj I :=
  cokernel.π (B.filtration.ι.app (op (p + 1))) ≫
    ambientExtension (J := (FilteredObject.gr p).obj I)
      (cokernelDescOrZero (A.filtration.ι.app (op (p + 1)))
        (f ≫ FilteredObject.grMapπ (FilteredObject.succHom p) I))
      (quotientMapHom A B u (p + 1))

/-- Descend one stage by the explicit two-component formula, for both stored extension
functions. The retraction is evaluated from `S.ambient`; only a graded piece uses choice. -/
def descend {I : FilteredObject C ℤᵒᵖ} [FilteredObject.IsFilteredInjective I]
    (p : ℤ) (S : StageExtension I (p + 1)) : StageExtension I p where
  ambient := fun f u ↦
    S.ambient (f ≫ retraction p S) u ≫ I.filtration.step (FilteredObject.succHom p) +
      ambientExtension (J := (FilteredObject.gr p).obj I)
        (f ≫ FilteredObject.grMapπ (FilteredObject.succHom p) I) u ≫ section_ p S
  filtered := fun A B f u ↦
    S.filtered A B (f ≫ retraction p S) u ≫ I.filtration.step (FilteredObject.succHom p) +
      gradedExtension A B p f u ≫ section_ p S

/-- The actual finite descending recursion. The initial zero-stage bound is used only in
its correctness laws, rather than as a certificate from which to select data. -/
def iterate (I : FilteredObject C ℤᵒᵖ) [FilteredObject.IsFilteredInjective I]
    (b : ℤ) : (n : ℕ) → StageExtension I (b - n)
  | 0 => by simpa using zero I b
  | n + 1 => by
      have S : StageExtension I ((b - (n + 1 : ℕ)) + 1) := by
        have heq : b - (n : ℤ) = b - (n + 1 : ℕ) + 1 := by omega
        exact heq ▸ iterate I b n
      exact descend (b - (n + 1 : ℕ)) S

end StageExtension

/-- The underlying extension map for fixed filtration bounds. This is total in the input
maps and contains no filtration-preservation, strictness or monomorphy proof argument. -/
def extendAtBoundsHom {I : FilteredObject.Finite C ℤᵒᵖ}
    [FilteredObject.IsFilteredInjective I.obj] (A B : FilteredObject C ℤᵒᵖ)
    (a b : ℤ) (hab : a ≤ b) (ha : I.obj.subobject (op a) = ⊤)
    (f : A.X ⟶ I.obj.X) (u : A.X ⟶ B.X) : B.X ⟶ I.obj.X := by
  let S : StageExtension I.obj a := by
    have heq : b - ((b - a).toNat : ℤ) = a := by omega
    exact heq ▸ StageExtension.iterate I.obj b (b - a).toNat
  have hTop := (I.obj.filtration.subobject_eq_top_iff (op a)).mp ha
  let e := asIso (I.obj.filtration.ι.app (op a))
  exact S.filtered A B (f ≫ e.inv) u ≫ I.obj.filtration.ι.app (op a)

/-- The underlying objectwise extension chooses only the input finite-filtration bounds.
All subsequent maps are evaluations of the explicit finite recursion. -/
def extendHom {I : FilteredObject.Finite C ℤᵒᵖ} [FilteredObject.IsFilteredInjective I.obj]
    (A B : FilteredObject C ℤᵒᵖ) (f : A.X ⟶ I.obj.X) (u : A.X ⟶ B.X) :
    B.X ⟶ I.obj.X := by
  have hI := I.obj.filtration.isFinite_iff_toDecreasing.mp I.property
  let a : ℤ := Classical.choose hI
  let b : ℤ := Classical.choose (Classical.choose_spec hI)
  have ha : I.obj.subobject (op a) = ⊤ :=
    (Classical.choose_spec (Classical.choose_spec hI)).1
  have hmin : I.obj.subobject (op (min a b)) = ⊤ := by
    apply le_antisymm le_top
    rw [← ha]
    exact I.obj.filtration.antitone (min_le_left a b)
  exact extendAtBoundsHom A B (min a b) b (min_le_right _ _) hmin f u

end CategoryTheory.FilteredObject.Finite.FilteredInjective
