/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ExactSequence
public import ReasLib.CategoryTheory.Filtration.Strict.Abelian.Graded

/-!
# Graded Exactness and the Coimage-Image Comparison

This file relates exactness of the canonical graded kernel and cokernel rows to the graded
coimage-image comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe v u

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace DecreasingFilteredObject.Hom

open DecreasingFilteredObject

variable [Abelian C]
variable {A B : DecreasingFilteredObject C}

namespace CoimageImageComparison

namespace Graded

namespace Kernel

end Kernel

namespace Cokernel

end Cokernel

/-- The five-term graded exactness condition is equivalent to its two three-term exactness
conditions. -/
theorem fiveTermExact_iff (f : A ⟶ B) (p : ℤ) :
    (ComposableArrows.mk₅
      (0 : 0 ⟶ (kernel f).gradedPiece p)
      (gradedPieceMap (kernelι f) p)
      (gradedPieceMap f p)
      (gradedPieceMap (toCokernel f) p)
      (0 : (cokernel f).gradedPiece p ⟶ 0)).Exact ↔
        ((DecreasingFilteredObject.Hom.Graded.Kernel.shortComplex f p).Exact ∧
          (DecreasingFilteredObject.Hom.Graded.Cokernel.shortComplex f p).Exact) := by
  constructor
  · intro h
    exact ⟨h.exact 1, h.exact 2⟩
  · rintro ⟨hKernel, hCokernel⟩
    refine ⟨⟨?_⟩, ?_⟩
    · intro i hi
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi' with rfl | rfl | rfl | rfl
      · exact zero_comp
      · exact (DecreasingFilteredObject.Hom.Graded.Kernel.shortComplex f p).zero
      · exact (DecreasingFilteredObject.Hom.Graded.Cokernel.shortComplex f p).zero
      · exact comp_zero
    · intro i hi
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi' with rfl | rfl | rfl | rfl
      · exact (ShortComplex.exact_iff_mono _ rfl).2
          (DecreasingFilteredObject.Hom.Graded.Kernel.mono f p)
      · exact hKernel
      · exact hCokernel
      · exact (ShortComplex.exact_iff_epi _ rfl).2
          (DecreasingFilteredObject.Hom.Graded.Cokernel.epi f p)

end Graded

end CoimageImageComparison

end DecreasingFilteredObject.Hom

end CategoryTheory
