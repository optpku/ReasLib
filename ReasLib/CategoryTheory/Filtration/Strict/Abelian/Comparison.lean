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

public import Mathlib.Algebra.Homology.ExactSequence
public import ReasLib.CategoryTheory.Filtration.GradedStrict

/-! # Exactness of the graded five-term sequence -/

@[expose] public section

namespace CategoryTheory.FilteredObject

open Limits ZeroObject

variable {C : Type*} {I : Type*} [Category* C] [Abelian C] [Category* I] {A B : FilteredObject C I}
  (f : A ⟶ B) {i j : I} (φ : i ⟶ j)

/-- The graded five-term sequence is exact precisely when the two interior
short complexes are exact. The outside maps are always monic and epic. -/
theorem exact_grMap_mk₅_iff :
    (ComposableArrows.mk₅
      (0 : 0 ⟶ (grMap φ).obj (kernel f))
      ((grMap φ).map (kernel.ι f)) ((grMap φ).map f) ((grMap φ).map (cokernel.π f))
      (0 : (grMap φ).obj (cokernel f) ⟶ 0)).Exact ↔
      ((ShortComplex.mk (kernel.ι f) f (kernel.condition f)).map (grMap φ)).Exact ∧
      ((ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).map (grMap φ)).Exact := by
  constructor
  · intro h
    exact ⟨h.exact 1, h.exact 2⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨?_⟩, ?_⟩
    · intro k hk
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact zero_comp
      · exact ((ShortComplex.mk (kernel.ι f) f (kernel.condition f)).map (grMap φ)).zero
      · exact ((ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).map (grMap φ)).zero
      · exact comp_zero
    · intro k hk
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact (ShortComplex.exact_iff_mono _ rfl).2
          (inferInstanceAs (Mono ((grMap φ).map (kernel.ι f))))
      · exact h₁
      · exact h₂
      · exact (ShortComplex.exact_iff_epi _ rfl).2
          (inferInstanceAs (Epi ((grMap φ).map (cokernel.π f))))

/-- Exactness of the five-term sequence is detected on the coimage-image comparison. -/
theorem exact_grMap_mk₅_iff_isIso :
    (ComposableArrows.mk₅
      (0 : 0 ⟶ (grMap φ).obj (kernel f))
      ((grMap φ).map (kernel.ι f)) ((grMap φ).map f) ((grMap φ).map (cokernel.π f))
      (0 : (grMap φ).obj (cokernel f) ⟶ 0)).Exact ↔
      IsIso ((grMap φ).map (Abelian.coimageImageComparison f)) :=
  (exact_grMap_mk₅_iff f φ).trans ((exact_grMap_kernel_ι_cokernel_π_iff f φ).symm.trans
    (exact_grMap_kernel_ι_cokernel_π_iff_isIso f φ))

end CategoryTheory.FilteredObject
