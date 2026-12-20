/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/FieldTheory/Normal/Basic.lean
  StacksCore/FieldTheory/Normal/Defs.lean
-/

module

public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.Galois.Basic
import ReasLib.FieldTheory.IntermediateField.Mapping

/-! # Normal extensions and the images of embeddings
-/

@[expose] public section

open IntermediateField

@[stacks 0BR3]
theorem normal_iff_splits_minpoly_of_adjoin_eq_top
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    {s : Set E} (hs : adjoin F s = ⊤) :
    Normal F E ↔ ∀ x ∈ s, IsAlgebraic F x ∧ ((minpoly F x).map (algebraMap F E)).Splits := by
  refine ⟨fun _ x _ ↦ ⟨Algebra.IsAlgebraic.isAlgebraic _, Normal.splits' _⟩, fun h ↦ ?_⟩
  simp_rw [isAlgebraic_iff_isIntegral] at h
  have : Algebra.IsAlgebraic F E :=
    topEquiv.isAlgebraic_iff.mp <| hs ▸ isAlgebraic_adjoin <| by grind
  exact ⟨fun x ↦ splits_of_mem_adjoin _ _ h <| by simp [hs]⟩

section fieldRange_of_normal
variable {F K L : Type*} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]

theorem AlgHom.fieldRange_eq_of_normal_extension
    [Normal F K] (f₁ f₂ : K →ₐ[F] L) : f₁.fieldRange = f₂.fieldRange := by
  algebraize [f₂.toRingHom]
  let K' := f₂.fieldRange
  let e : K ≃ₐ[F] K' := AlgEquiv.ofInjectiveField f₂
  have : Normal F K' := e.transfer_normal.mp ‹_›
  let f' := f₁.comp e.symm.toAlgHom
  simpa [f', fieldRange_comp, e.symm.fieldRange_eq_top, K', ← AlgHom.fieldRange_eq_map]
    using f'.fieldRange_of_normal

variable [Algebra K L] [IsScalarTower F K L]

theorem AlgHom.fieldRange_eq_algebraMap_of_normal
    [Normal F K] (f : K →ₐ[F] L) : f.fieldRange = (Algebra.algHom F K L).fieldRange :=
  f.fieldRange_eq_of_normal_extension _

theorem AlgHom.mem_range_of_normal
    [Normal F K] (f : K →ₐ[F] L) (x : K) : f x ∈ Set.range (algebraMap K L) := by
  change f x ∈ (Algebra.algHom F K L).fieldRange
  rw [← f.fieldRange_eq_algebraMap_of_normal]
  simp

end fieldRange_of_normal

/-- The underlying function of `AlgEquiv.restrictNormalHom` is `σ ↦ σ.restrictNormal E`. -/
@[simp] theorem AlgEquiv.coe_restrictNormalHom (F E K₁ : Type*) [Field F] [Field K₁] [Field E]
    [Algebra F K₁] [Algebra F E] [Algebra E K₁] [IsScalarTower F E K₁] [Normal F E] :
    ⇑(AlgEquiv.restrictNormalHom (F := F) (K₁ := K₁) E) = (restrictNormal · E) := rfl

/-- Every embedding into a normal extension extends to an automorphism of that extension. -/
theorem AlgHom.exists_aut_extension {K M L : Type*} [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
    [Normal K L] (σ : M →ₐ[K] L) :
    ∃ τ : Gal(L/K), τ.toAlgHom.comp (IsScalarTower.toAlgHom K M L) = σ := by
  refine ⟨AlgEquiv.ofBijective (σ.liftNormal L) (AlgHom.normal_bijective K L L _), ?_⟩
  ext x
  exact σ.liftNormal_commutes L x
