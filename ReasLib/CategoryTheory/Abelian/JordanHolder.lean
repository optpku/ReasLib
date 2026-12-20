/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Abelian/JordanHolder.lean
-/

module

public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.Order.JordanHolder
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Abelian.FiniteLength
public import ReasLib.CategoryTheory.Abelian.Subobject
public import ReasLib.CategoryTheory.Subobject.Cardinal
public import ReasLib.CategoryTheory.Subobject.Quotient
import ReasLib.Tactic.StacksAttribute

/-! # The second isomorphism theorem and finite filtrations by simple quotients -/

@[expose] public section

open CategoryTheory.Limits

universe v u

namespace CategoryTheory

namespace Subobject

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A : C}

/-- The inclusion `X ⊓ Y ⊆ Y ⊆ X ⊔ Y` followed by the quotient map `X ⊔ Y ⟶ (X ⊔ Y) / X`
annihilates `X ⊓ Y`. -/
theorem subquotientSecondComparison_condition (X Y : Subobject A) :
    Subobject.ofLE (X ⊓ Y) Y _root_.inf_le_right ≫
        (Subobject.ofLE Y (X ⊔ Y) _root_.le_sup_right ≫
          subobjectToSubquotient (_root_.le_sup_left : X ≤ X ⊔ Y)) = 0 := by
  rw [← Category.assoc, Subobject.ofLE_comp_ofLE,
    ← Subobject.ofLE_comp_ofLE (X ⊓ Y) X (X ⊔ Y) _root_.inf_le_left _root_.le_sup_left,
    Category.assoc, subobjectToSubquotient_comp_zero, Limits.comp_zero]

/-- The canonical comparison `Y / (X ⊓ Y) ⟶ (X ⊔ Y) / X` of the second isomorphism theorem,
induced by the inclusion `Y ⟶ X ⊔ Y` through the cokernel property of `Y ⟶ Y / (X ⊓ Y)`. -/
noncomputable def subquotientSecondComparison (X Y : Subobject A) :
    subobjectSubquotient (_root_.inf_le_right : X ⊓ Y ≤ Y) ⟶
      subobjectSubquotient (_root_.le_sup_left : X ≤ X ⊔ Y) :=
  (subobjectToSubquotient_isCokernel (_root_.inf_le_right : X ⊓ Y ≤ Y)).desc
    (CokernelCofork.ofπ _ (subquotientSecondComparison_condition X Y))

/-- The second isomorphism comparison is characterized by the quotient maps out of `Y`. -/
@[reassoc (attr := simp)]
theorem subobjectToSubquotient_comp_subquotientSecondComparison (X Y : Subobject A) :
    subobjectToSubquotient (_root_.inf_le_right : X ⊓ Y ≤ Y) ≫
        subquotientSecondComparison X Y =
      Subobject.ofLE Y (X ⊔ Y) _root_.le_sup_right ≫
        subobjectToSubquotient (_root_.le_sup_left : X ≤ X ⊔ Y) :=
  (subobjectToSubquotient_isCokernel (_root_.inf_le_right : X ⊓ Y ≤ Y)).fac
    (CokernelCofork.ofπ _ (subquotientSecondComparison_condition X Y)) WalkingParallelPair.one

/-- The second isomorphism comparison is monic: quotienting `Y` by `X ⊓ Y` removes exactly
the kernel of its map to `(X ⊔ Y) / X`. -/
instance subquotientSecondComparison_mono (X Y : Subobject A) :
    Mono (subquotientSecondComparison X Y) := by
  let i := Subobject.ofLE (X ⊓ Y) Y _root_.inf_le_right
  let f := Subobject.ofLE Y (X ⊔ Y) _root_.le_sup_right ≫
    subobjectToSubquotient (_root_.le_sup_left : X ≤ X ⊔ Y)
  have hKernel : kernelSubobject f = Subobject.mk i := by
    apply le_antisymm
    · let k := (kernelSubobject f).arrow
      have hk : (k ≫ Y.arrow) ≫ cokernel.π X.arrow = 0 := by
        have hcomp : f ≫ (subobjectSubquotientSubobject
            (_root_.le_sup_left : X ≤ X ⊔ Y)).arrow = Y.arrow ≫ cokernel.π X.arrow := by
          dsimp [f]
          erw [Category.assoc, subobjectToSubquotient_comp_subobjectSubquotientInclusion,
            ← Category.assoc, Subobject.ofLE_arrow]
        calc
          (k ≫ Y.arrow) ≫ cokernel.π X.arrow =
              k ≫ (Y.arrow ≫ cokernel.π X.arrow) := Category.assoc _ _ _
          _ = k ≫ (f ≫ (subobjectSubquotientSubobject
              (_root_.le_sup_left : X ≤ X ⊔ Y)).arrow) := by rw [hcomp]
          _ = (k ≫ f) ≫ _ := (Category.assoc _ _ _).symm
          _ = 0 := by
            rw [show k ≫ f = 0 from kernelSubobject_arrow_comp f]
            exact Limits.zero_comp
      let a := Abelian.monoLift X.arrow (k ≫ Y.arrow) hk
      have ha : a ≫ X.arrow = k ≫ Y.arrow := Abelian.monoLift_comp _ _ _
      refine Subobject.le_mk_of_comm ((Subobject.inf_isPullback X Y).lift a k ha) ?_
      exact (Subobject.inf_isPullback X Y).lift_snd a k ha
    · apply le_kernelSubobject
      rw [← Subobject.underlyingIso_hom_comp_eq_mk i, Category.assoc]
      change (Subobject.underlyingIso i).hom ≫
        (Subobject.ofLE (X ⊓ Y) Y _root_.inf_le_right ≫ _) = 0
      rw [subquotientSecondComparison_condition, comp_zero]
  let R₁ := ShortComplex.mk i
    (subobjectToSubquotient (_root_.inf_le_right : X ⊓ Y ≤ Y))
    (subobjectToSubquotient_comp_zero _)
  let R₂ := ShortComplex.mk i f (subquotientSecondComparison_condition X Y)
  have hR₂ : R₂.Exact := by
    rw [ShortComplex.exact_iff_image_eq_kernel]
    change imageSubobject i = kernelSubobject f
    rw [imageSubobject_mono, hKernel]
  let φ : R₁ ⟶ R₂ :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := subquotientSecondComparison X Y
      comm₁₂ := by simp [R₁, R₂]
      comm₂₃ := by
        dsimp [R₁, R₂, f]
        simp }
  exact ShortComplex.mono_of_epi_of_epi_of_mono φ hR₂
    inferInstance inferInstance inferInstance

/-- The second isomorphism comparison is epic: the images of `X` and `Y` generate `X ⊔ Y`,
and the quotient by `X` kills the image of `X`. -/
instance subquotientSecondComparison_epi (X Y : Subobject A) :
    Epi (subquotientSecondComparison X Y) := by
  have hEpi : Epi (Subobject.ofLE Y (X ⊔ Y) _root_.le_sup_right ≫
      subobjectToSubquotient (_root_.le_sup_left : X ≤ X ⊔ Y)) := by
    apply Preadditive.epi_of_cancel_zero
    intro T g hg
    let h := subobjectToSubquotient (_root_.le_sup_left : X ≤ X ⊔ Y) ≫ g
    have hX : Subobject.ofLE X (X ⊔ Y) _root_.le_sup_left ≫ h = 0 := by
      dsimp only [h]
      rw [← Category.assoc, subobjectToSubquotient_comp_zero, zero_comp]
    have hY : Subobject.ofLE Y (X ⊔ Y) _root_.le_sup_right ≫ h = 0 := by
      simpa [h, Category.assoc] using hg
    let K := Subobject.mk ((kernelSubobject h).arrow ≫ (X ⊔ Y).arrow)
    have hsup : X ⊔ Y ≤ K := by
      apply sup_le
      · apply Subobject.le_mk_of_comm
          (factorThruKernelSubobject h
            (Subobject.ofLE X (X ⊔ Y) _root_.le_sup_left) hX)
        rw [← Category.assoc, factorThruKernelSubobject_comp_arrow, Subobject.ofLE_arrow]
      · apply Subobject.le_mk_of_comm
          (factorThruKernelSubobject h
            (Subobject.ofLE Y (X ⊔ Y) _root_.le_sup_right) hY)
        rw [← Category.assoc, factorThruKernelSubobject_comp_arrow, Subobject.ofLE_arrow]
    have hid : Subobject.ofLEMk (X ⊔ Y)
        ((kernelSubobject h).arrow ≫ (X ⊔ Y).arrow) hsup ≫
          (kernelSubobject h).arrow = 𝟙 _ := by
      apply (cancel_mono (X ⊔ Y).arrow).1
      rw [Category.assoc, Subobject.ofLEMk_comp, Category.id_comp]
    have hh : h = 0 := by
      calc
        h = (Subobject.ofLEMk (X ⊔ Y)
            ((kernelSubobject h).arrow ≫ (X ⊔ Y).arrow) hsup ≫
              (kernelSubobject h).arrow) ≫ h := by rw [hid, Category.id_comp]
        _ = 0 := by rw [Category.assoc, kernelSubobject_arrow_comp, comp_zero]
    exact (cancel_epi
      (subobjectToSubquotient (_root_.le_sup_left : X ≤ X ⊔ Y))).1 (by simpa using hh)
  exact @epi_of_epi_fac _ _ _ _ _ _ _ _ hEpi
    (subobjectToSubquotient_comp_subquotientSecondComparison X Y)

/-- Second isomorphism theorem: the canonical comparison `Y / (X ⊓ Y) ⟶ (X ⊔ Y) / X` is an
isomorphism, with inverse supplied by the balanced construction for abelian categories. -/
instance subquotientSecondComparison_isIso (X Y : Subobject A) :
    IsIso (subquotientSecondComparison X Y) :=
  isIso_of_mono_of_epi (subquotientSecondComparison X Y)

/-- The second isomorphism theorem for canonical subquotients: `(X ⊔ Y) / X ≅ Y / (X ⊓ Y)`,
inverse to the canonical comparison induced by `Y ⟶ X ⊔ Y`. -/
noncomputable def subquotientSecondIso (X Y : Subobject A) :
    subobjectSubquotient (_root_.le_sup_left : X ≤ X ⊔ Y) ≅
      subobjectSubquotient (_root_.inf_le_right : X ⊓ Y ≤ Y) :=
  (asIso (subquotientSecondComparison X Y)).symm

/-- The inverse of the second isomorphism is the canonical comparison. -/
@[simp]
theorem subquotientSecondIso_inv (X Y : Subobject A) :
    (subquotientSecondIso X Y).inv = subquotientSecondComparison X Y := rfl

end Subobject

end CategoryTheory

variable {C : Type*} [Category* C] [CategoryTheory.Abelian C]

namespace CategoryTheory

open Limits

/-- The short exact sequence `0 ⟶ A ⟶ B ⟶ B/A ⟶ 0` for subobjects `A ≤ B`. -/
private lemma shortExact_cokernel_ofLE {X : C} {A B : Subobject X} (h : A ≤ B) :
    (ShortComplex.mk (Subobject.ofLE A B h) (cokernel.π (Subobject.ofLE A B h))
      (by simp)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance

/-- If `A ≤ B` are subobjects of `X` with `A` Artinian and simple quotient, then `B` is
Artinian. This is 0FCH applied to `0 ⟶ A ⟶ B ⟶ B/A ⟶ 0`. -/
lemma isArtinianObject_of_le {X : C} {A B : Subobject X} (h : A ≤ B) [IsArtinianObject (A : C)]
    [Simple (cokernel (Subobject.ofLE A B h))] : IsArtinianObject (B : C) := by
  have := isArtinianObject_of_simple (cokernel (Subobject.ofLE A B h))
  exact (shortExact_cokernel_ofLE h).isArtinianObject_X₂

/-- If `A ≤ B` are subobjects of `X` with `A` Noetherian and simple quotient, then `B` is
Noetherian. This is 0FCI applied to `0 ⟶ A ⟶ B ⟶ B/A ⟶ 0`. -/
lemma isNoetherianObject_of_le {X : C} {A B : Subobject X} (h : A ≤ B) [IsNoetherianObject (A : C)]
    [Simple (cokernel (Subobject.ofLE A B h))] : IsNoetherianObject (B : C) := by
  have := isNoetherianObject_of_simple (cokernel (Subobject.ofLE A B h))
  exact (shortExact_cokernel_ofLE h).isNoetherianObject_X₂

/-- Induction along a filtration `a 0 = ⊥, …, a n = ⊤`: a property holding for `⊥` and
passing from `a i` to `a (i + 1)` holds for `⊤`. -/
private lemma subobject_top_of_filtration {X : C} (P : Subobject X → Prop) (a : ℕ → Subobject X)
    (n : ℕ) (h0 : a 0 = ⊥) (hn : a n = ⊤) (hbot : P ⊥)
    (hstep : ∀ i, i < n → P (a i) → P (a (i + 1))) : P ⊤ := by
  have key : ∀ i, i ≤ n → P (a i) := fun i => by
    induction i with
    | zero => exact fun _ => h0 ▸ hbot
    | succ k ih => exact fun (hk : k < n) => hstep k hk (ih hk.le)
  exact hn ▸ key n le_rfl

/-- An object carrying a finite filtration with simple subquotients is Artinian. -/
lemma isArtinianObject_of_filtration {X : C} (a : ℕ → Subobject X) (n : ℕ)
    (h0 : a 0 = ⊥) (hn : a n = ⊤) (hle : ∀ i, i < n → a i ≤ a (i + 1))
    (hs : ∀ i (hi : i < n), Simple (cokernel (Subobject.ofLE _ _ (hle i hi)))) :
    IsArtinianObject X := by
  have := subobject_top_of_filtration (fun A => IsArtinianObject (A : C)) a n h0 hn
    (isArtinianObject_of_isZero (IsZero.of_iso (isZero_zero C) Subobject.botCoeIsoZero))
    fun i hi _ => by
      have := hs i hi
      exact isArtinianObject_of_le (hle i hi)
  exact isArtinianObject_of_mono (inv (⊤ : Subobject X).arrow)

/-- An object carrying a finite filtration with simple subquotients is Noetherian. -/
lemma isNoetherianObject_of_filtration {X : C} (a : ℕ → Subobject X) (n : ℕ)
    (h0 : a 0 = ⊥) (hn : a n = ⊤) (hle : ∀ i, i < n → a i ≤ a (i + 1))
    (hs : ∀ i (hi : i < n), Simple (cokernel (Subobject.ofLE _ _ (hle i hi)))) :
    IsNoetherianObject X := by
  have := subobject_top_of_filtration (fun A => IsNoetherianObject (A : C)) a n h0 hn
    (isNoetherianObject_of_isZero (IsZero.of_iso (isZero_zero C) Subobject.botCoeIsoZero))
    fun i hi _ => by
      have := hs i hi
      exact isNoetherianObject_of_le (hle i hi)
  exact isNoetherianObject_of_mono (inv (⊤ : Subobject X).arrow)

/-- An Artinian and Noetherian object carries a finite filtration with simple
subquotients. -/
lemma exists_filtration_of_isArtinianObject_of_isNoetherianObject (X : C)
    [IsArtinianObject X] [IsNoetherianObject X] :
    ∃ (a : ℕ → Subobject X) (n : ℕ) (hle : ∀ i, i < n → a i ≤ a (i + 1)),
      a 0 = ⊥ ∧ a n = ⊤ ∧
        ∀ i (hi : i < n), Simple (cokernel (Subobject.ofLE _ _ (hle i hi))) := by
  obtain ⟨a, h0, n, hn, hcov⟩ :=
    exists_covBy_seq_of_wellFoundedLT_wellFoundedGT_of_le (bot_le : (⊥ : Subobject X) ≤ ⊤)
  exact ⟨a, n, fun i hi => (hcov i hi).le, h0, hn,
    fun i hi => (Subobject.covBy_iff_simple_cokernel_ofLE _).mp (hcov i hi)⟩

/-- **Stacks 0FCJ**: an object of an abelian category is Artinian and Noetherian if and
only if it admits a finite filtration by subobjects with simple successive quotients. -/
@[stacks 0FCJ]
lemma isFiniteLengthObject_iff_exists_filtration (X : C) :
    IsFiniteLengthObject X ↔
      ∃ (a : ℕ → Subobject X) (n : ℕ) (hle : ∀ i, i < n → a i ≤ a (i + 1)),
        a 0 = ⊥ ∧ a n = ⊤ ∧
          ∀ i (hi : i < n), Simple (cokernel (Subobject.ofLE _ _ (hle i hi))) := by
  rw [isFiniteLengthObject_iff]
  refine ⟨fun ⟨_, _⟩ => exists_filtration_of_isArtinianObject_of_isNoetherianObject X,
    fun ⟨a, n, hle, h0, hn, hs⟩ => ⟨?_, ?_⟩⟩
  · exact isArtinianObject_of_filtration a n h0 hn hle hs
  · exact isNoetherianObject_of_filtration a n h0 hn hle hs

end CategoryTheory
