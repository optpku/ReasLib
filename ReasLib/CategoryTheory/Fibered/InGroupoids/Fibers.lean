/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/FiberedInGroupoids.lean
  StacksCore/CategoryTheory/FiberedInGroupoidsEquiv.lean
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Groupoid
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic

/-! # Lifts and fibres of categories fibred in groupoids -/

@[expose] public section

open CategoryTheory Functor

namespace CategoryTheory.Functor.IsFibered.InGroupoids

variable {𝒮 𝒞 : Type*} [Category 𝒮] [Category 𝒞] {p : 𝒮 ⥤ 𝒞}

/-- In a category fibred in groupoids, a lift is strongly Cartesian over its given base arrow. -/
theorem isStronglyCartesian_homLift (hp : InGroupoids p) {R S : 𝒞} {a b : 𝒮}
    (f : R ⟶ S) (φ : a ⟶ b) [h : p.IsHomLift f φ] : p.IsStronglyCartesian f φ := by
  cases h
  infer_instance

/-- The lifting formulation of a category fibred in groupoids. -/
@[stacks 003S]
theorem iff_lifts :
    InGroupoids p ↔
      (∀ {V U : 𝒞} (f : V ⟶ U) (x : 𝒮), p.obj x = U →
        ∃ (y : 𝒮) (φ : y ⟶ x), p.IsHomLift f φ) ∧
      (∀ {x y z : 𝒮} (φ : y ⟶ x) (ψ : z ⟶ x) (f : p.obj z ⟶ p.obj y),
        f ≫ p.map φ = p.map ψ → ∃! χ : z ⟶ y, p.map χ = f ∧ χ ≫ φ = ψ) := by
  constructor
  · intro hp
    constructor
    · intro V U f x hx
      exact ⟨IsPreFibered.pullbackObj hx f, IsPreFibered.pullbackMap hx f, inferInstance⟩
    · intro x y z φ ψ f hf
      obtain ⟨χ, ⟨hχ, fac⟩, uniq⟩ :=
        IsStronglyCartesian.universal_property p (p.map φ) φ f (p.map ψ) hf.symm ψ
      refine ⟨χ, ⟨(IsHomLift.eq_of_isHomLift p f χ).symm, fac⟩, ?_⟩
      rintro χ' ⟨h, h'⟩
      exact uniq χ' ⟨h ▸ IsHomLift.map χ', h'⟩
  · rintro ⟨exists_lift, unique_lift⟩
    have strong {R S : 𝒞} {a b : 𝒮} (f : R ⟶ S) (φ : a ⟶ b) (h : p.IsHomLift f φ) :
        p.IsStronglyCartesian f φ := by
      cases h
      refine ⟨fun {a'} g φ' hlift => ?_⟩
      obtain ⟨χ, ⟨hχ, fac⟩, uniq⟩ := unique_lift φ φ' g (IsHomLift.eq_of_isHomLift p _ φ')
      refine ⟨χ, ⟨hχ ▸ IsHomLift.map χ, fac⟩, ?_⟩
      rintro χ' ⟨h, h'⟩
      exact uniq χ' ⟨(IsHomLift.eq_of_isHomLift p g χ').symm, h'⟩
    have : p.IsFibered := IsFibered.of_exists_isStronglyCartesian (fun a _ f => by
      obtain ⟨b, φ, hφ⟩ := exists_lift f a rfl
      exact ⟨b, φ, strong f φ hφ⟩)
    exact { all_isCartesian := fun φ => by
              have := strong _ φ (IsHomLift.map φ)
              infer_instance }

/-- Each fibre of a category fibred in groupoids is a groupoid. -/
theorem fiber_isGroupoid (hp : InGroupoids p) (S : 𝒞) :
    IsGroupoid (p.Fiber S) where
  all_isIso {a b} f := by
    set φ0 : (Fiber.fiberInclusion (p := p) (S := S)).obj a ⟶
        (Fiber.fiberInclusion (p := p) (S := S)).obj b := Fiber.fiberInclusion.map f with hφ0
    have := hp.isStronglyCartesian_homLift (𝟙 S) φ0
    have hf : IsIso φ0 := IsStronglyCartesian.isIso_of_base_isIso (p := p) (f := 𝟙 S) φ0
    have hinv : p.IsHomLift (𝟙 S) (@CategoryTheory.inv _ _ _ _ φ0 hf) := by
      simpa using IsHomLift.inv (p := p) (f := 𝟙 S) (φ := φ0)
    refine ⟨⟨⟨@CategoryTheory.inv _ _ _ _ φ0 hf, hinv⟩, ?_, ?_⟩⟩
    · apply Fiber.fiberInclusion.map_injective
      simp only [Functor.map_comp, Functor.map_id]
      change φ0 ≫ @CategoryTheory.inv _ _ _ _ φ0 hf = _
      simp
    · apply Fiber.fiberInclusion.map_injective
      simp only [Functor.map_comp, Functor.map_id]
      change @CategoryTheory.inv _ _ _ _ φ0 hf ≫ φ0 = _
      simp

/-- If `p` is a fibred category whose fibres are groupoids, then **every** morphism is
strongly cartesian over its image (the substantive content of Stacks 003V). -/
theorem isStronglyCartesian_of_fiber_isGroupoid [p.IsFibered]
    (hg : ∀ S, IsGroupoid (p.Fiber S)) {x y : 𝒮} (φ : y ⟶ x) :
    p.IsStronglyCartesian (p.map φ) φ := by
  -- chosen strongly cartesian lift of `p.map φ` ending at `x`
  set w : 𝒮 := IsPreFibered.pullbackObj (rfl : p.obj x = p.obj x) (p.map φ) with hw
  set φc : w ⟶ x := IsPreFibered.pullbackMap (rfl : p.obj x = p.obj x) (p.map φ) with hφc
  have : p.IsHomLift (p.map φ) φ := IsHomLift.map φ
  -- factor φ through φc: v : y ⟶ w over 𝟙, with v ≫ φc = φ
  set v : y ⟶ w := IsStronglyCartesian.map p (p.map φ) φc
    (show p.map φ = 𝟙 (p.obj y) ≫ p.map φ by simp) φ with hv
  have hvfac : v ≫ φc = φ := IsStronglyCartesian.fac p (p.map φ) φc _ φ
  have hvlift : p.IsHomLift (𝟙 (p.obj y)) v := IsStronglyCartesian.map_isHomLift p (p.map φ) φc _ φ
  -- v is a morphism of the fibre over `p.obj y`; that fibre is a groupoid, so v is iso
  have hwproj : p.obj w = p.obj y :=
    IsPreFibered.pullbackObj_proj (rfl : p.obj x = p.obj x) (p.map φ)
  let yF : p.Fiber (p.obj y) := ⟨y, rfl⟩
  let wF : p.Fiber (p.obj y) := ⟨w, hwproj⟩
  let vF : yF ⟶ wF := ⟨v, hvlift⟩
  have : IsGroupoid (p.Fiber (p.obj y)) := hg (p.obj y)
  have hvFiso : IsIso vF := IsGroupoid.all_isIso vF
  have : IsIso v := by
    have : IsIso (Fiber.fiberInclusion.map vF) := inferInstance
    simpa [Fiber.fiberInclusion, vF] using this
  -- φ = v ≫ φc with v iso over 𝟙 and φc strongly cartesian
  have : p.IsStronglyCartesian (𝟙 (p.obj y)) v := IsStronglyCartesian.of_isIso p (𝟙 (p.obj y)) v
  have hcomp : p.IsStronglyCartesian (𝟙 (p.obj y) ≫ p.map φ) (v ≫ φc) :=
    IsStronglyCartesian.comp p
  rw [hvfac, Category.id_comp] at hcomp
  exact hcomp

/-- A functor is fibred in groupoids exactly when it is fibred and every fibre is a groupoid. -/
@[stacks 003V]
theorem iff_isFibered_fibersGroupoid :
    InGroupoids p ↔ p.IsFibered ∧ ∀ S, IsGroupoid (p.Fiber S) := by
  constructor
  · exact fun hp => ⟨hp.toIsFibered, hp.fiber_isGroupoid⟩
  · rintro ⟨hp, hg⟩
    exact { all_isCartesian := fun φ => by
              have := isStronglyCartesian_of_fiber_isGroupoid hg φ
              infer_instance }

end CategoryTheory.Functor.IsFibered.InGroupoids
