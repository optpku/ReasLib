/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/GradedObject/Abelian.lean
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.CategoryTheory.GradedObject.Preadditive

/-! # Kernels, cokernels and exactness of graded objects -/

@[expose] public section

open CategoryTheory Category Limits

namespace CategoryTheory.GradedObject

universe w v' u' v u

variable {β : Type w} {C : Type u} [Category.{v} C]

section Kernels

variable [HasZeroMorphisms C] [HasEqualizers C] {X Y : GradedObject β C}

/-- Kernels of morphisms of graded objects are computed degreewise. -/
noncomputable def kernelIsoApply (f : X ⟶ Y) (b : β) : kernel f b ≅ kernel (f b) :=
  PreservesKernel.iso (eval b) f

@[reassoc (attr := simp)]
lemma kernelIsoApply_hom_ι (f : X ⟶ Y) (b : β) :
    (kernelIsoApply f b).hom ≫ kernel.ι (f b) = kernel.ι f b := by
  simpa [kernelIsoApply] using kernelComparison_comp_ι f (eval b)

@[reassoc (attr := simp)]
lemma kernelIsoApply_inv_ι (f : X ⟶ Y) (b : β) :
    (kernelIsoApply f b).inv ≫ kernel.ι f b = kernel.ι (f b) := by simp [Iso.inv_comp_eq]

end Kernels

section Cokernels

variable [HasZeroMorphisms C] [HasCoequalizers C] {X Y : GradedObject β C}

/-- Cokernels of morphisms of graded objects are computed degreewise. -/
noncomputable def cokernelIsoApply (f : X ⟶ Y) (b : β) : cokernel f b ≅ cokernel (f b) :=
  PreservesCokernel.iso (eval b) f

@[reassoc (attr := simp)]
lemma π_cokernelIsoApply_inv (f : X ⟶ Y) (b : β) :
    cokernel.π (f b) ≫ (cokernelIsoApply f b).inv = cokernel.π f b := by
  simpa [cokernelIsoApply] using π_comp_cokernelComparison f (eval b)

@[reassoc (attr := simp)]
lemma π_cokernelIsoApply_hom (f : X ⟶ Y) (b : β) :
    cokernel.π f b ≫ (cokernelIsoApply f b).hom = cokernel.π (f b) := by simp [← Iso.eq_comp_inv]

end Cokernels

section Abelian

variable [Abelian C]

variable (S : ShortComplex (GradedObject β C))

/-- A short complex of graded objects is exact if it is so in each degree. -/
lemma exact_of_componentwise_exact (hS : ∀ b, (S.map (eval b)).Exact) : S.Exact := by
  simp only [ShortComplex.exact_iff_isZero_homology, isZero_iff] at hS ⊢
  exact fun b => .of_iso (hS b) (S.mapHomologyIso (eval b)).symm

/-- A short complex of graded objects is exact iff it is so in each degree. -/
lemma exact_iff_componentwise_exact : S.Exact ↔ ∀ b, (S.map (eval b)).Exact :=
  ⟨fun h b => h.map (eval b), exact_of_componentwise_exact S⟩

/-- A short complex of graded objects is short exact if it is so in each degree. -/
lemma shortExact_of_componentwise_shortExact (h : ∀ b, (S.map (eval b)).ShortExact) :
    S.ShortExact where
  mono_f := mono_of_mono_apply _ fun b => (h b).mono_f
  epi_g := epi_of_epi_apply _ fun b => (h b).epi_g
  exact := exact_of_componentwise_exact _ fun b => (h b).exact

/-- A short complex of graded objects is short exact iff it is so in each degree. -/
lemma shortExact_iff_componentwise_shortExact : S.ShortExact ↔ ∀ b, (S.map (eval b)).ShortExact :=
  ⟨fun h b => h.map_of_exact (eval b), shortExact_of_componentwise_shortExact S⟩

end Abelian

end CategoryTheory.GradedObject
