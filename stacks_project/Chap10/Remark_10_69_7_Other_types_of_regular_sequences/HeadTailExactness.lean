/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap10.Remark_10_69_7_Other_types_of_regular_sequences.SingletonDifferential
import StacksCheckRecall

@[expose] public section

noncomputable section

/-!
Head/tail exactness support for Remark 10.69.7 (Other types of regular sequences).
@stack 061T
-/

universe u

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Set
open scoped Pointwise TensorProduct

namespace RingTheory.Sequence

variable {R : Type u} [CommRing R]

/-- Helper for Remark 10.69.7 (Other types of regular sequences): the principal quotient module
`A / (r)` is canonically the same `A`-module as `QuotSMulTop r A`. -/
noncomputable def principal_quotient_linearEquiv_quotSMulTop
    {A : Type u} [CommRing A] (r : A) :
    QuotSMulTop r A ≃ₗ[A] A ⧸ Ideal.span ({r} : Set A) := by
  -- Proof comment: both sides are quotients of the regular module `A` by the same principal
  -- submodule, presented once as `r • ⊤` and once as `Ideal.span {r}`.
  refine Submodule.quotEquivOfEq _ _ ?_
  calc
    r • (⊤ : Submodule A A) = (Ideal.span ({r} : Set A) : Ideal A) • (⊤ : Submodule A A) := by
      simpa using (Submodule.ideal_span_singleton_smul r (⊤ : Submodule A A)).symm
    _ = (Ideal.span ({r} : Set A) : Ideal A) := by
      simpa using (Ideal.smul_top_eq_map (R := A) (S := A) (Ideal.span ({r} : Set A)))

/-- Helper for Remark 10.69.7 (Other types of regular sequences): the normalized incoming
head/tail row map in degree `i ≥ 2` on the tensor-side product model. -/
noncomputable def head_tail_row_left_map {A : Type u} [CommRing A]
    {U₂ : Type u} [AddCommGroup U₂] [Module A U₂]
    {U₁ : Type u} [AddCommGroup U₁] [Module A U₁]
    {U₀ : Type u} [AddCommGroup U₀] [Module A U₀]
    {r : A} (d₂ : U₂ →ₗ[A] U₁) (d₁ : U₁ →ₗ[A] U₀) :
    (U₂ × U₁) →ₗ[A] (U₁ × U₀) :=
  (((d₂.comp (LinearMap.fst A U₂ U₁)) + r • (LinearMap.snd A U₂ U₁)).prod
    ((-d₁).comp (LinearMap.snd A U₂ U₁)))

/-- Helper for Remark 10.69.7 (Other types of regular sequences): the normalized outgoing
head/tail row map in degree `i ≥ 2` on the tensor-side product model. -/
noncomputable def head_tail_row_right_map {A : Type u} [CommRing A]
    {U₁ : Type u} [AddCommGroup U₁] [Module A U₁]
    {U₀ : Type u} [AddCommGroup U₀] [Module A U₀]
    {Uneg1 : Type u} [AddCommGroup Uneg1] [Module A Uneg1]
    {r : A} (d₁ : U₁ →ₗ[A] U₀) (d₀ : U₀ →ₗ[A] Uneg1) :
    (U₁ × U₀) →ₗ[A] (U₀ × Uneg1) :=
  (((d₁.comp (LinearMap.fst A U₁ U₀)) + r • (LinearMap.snd A U₁ U₀)).prod
    ((-d₀).comp (LinearMap.snd A U₁ U₀)))

/-- Helper for Remark 10.69.7 (Other types of regular sequences): the normalized outgoing low-row
map in degree `1` on the tensor-side product model. -/
noncomputable def head_tail_low_row_right_map {A : Type u} [CommRing A]
    {U₁ : Type u} [AddCommGroup U₁] [Module A U₁]
    {U₀ : Type u} [AddCommGroup U₀] [Module A U₀]
    {r : A} (d₁ : U₁ →ₗ[A] U₀) :
    (U₁ × U₀) →ₗ[A] U₀ :=
  (d₁.comp (LinearMap.fst A U₁ U₀)) + r • (LinearMap.snd A U₁ U₀)

end RingTheory.Sequence

@[stacks 061T "principal quotient comparison"]
#check @RingTheory.Sequence.principal_quotient_linearEquiv_quotSMulTop

@[stacks 061T "head-tail incoming row map"]
#check @RingTheory.Sequence.head_tail_row_left_map
@[stacks 061T "head-tail outgoing row map"]
#check @RingTheory.Sequence.head_tail_row_right_map
@[stacks 061T "head-tail low-row map"]
#check @RingTheory.Sequence.head_tail_low_row_right_map

