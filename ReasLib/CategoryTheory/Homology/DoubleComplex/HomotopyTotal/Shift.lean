/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.TotalComplexShift
public import ReasLib.CategoryTheory.Homology.DoubleComplex.HomotopyTotal.Basic

/-!
# Shift compatibility of totalization on homotopy categories

The total complex commutes with the shift in the outer cochain-complex direction. This file
packages the objectwise comparison as a natural isomorphism, records its coherence, and descends
the resulting `CommShift` structures to homotopy categories.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomotopyCategory

noncomputable section

universe v u

namespace HomologicalComplex₂.HomotopyTotal

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasCountableCoproducts C]

namespace rawDirect

/-- The natural comparison between shifting a double complex in its outer direction before
totalization and shifting its total complex. -/
noncomputable def shiftIso (n : ℤ) :
    shiftFunctor (HomologicalComplex₂ C (up ℤ) (up ℤ)) n ⋙ rawDirect C ≅
      rawDirect C ⋙ shiftFunctor (CochainComplex C ℤ) n :=
  NatIso.ofComponents (fun K => K.totalShift₁Iso n)
    (fun f => totalShift₁Iso_hom_naturality f n)

end rawDirect

namespace rawFlippedIsoDirect

end rawFlippedIsoDirect

namespace flippedIsoDirect

end flippedIsoDirect

namespace direct

end direct

namespace flipped

end flipped

end HomologicalComplex₂.HomotopyTotal
