/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import ReasLib.CategoryTheory.Monoidal.RightInternalHom.BraidedClosed
import Mathlib.Tactic.CrossRefAttribute

/-!
# Triangulated internal Hom

For the target variable, internal Hom is the right adjoint of tensoring with its fixed source.
For the contravariant source variable, tensoring with every testing object is needed instead.
The tensor bifunctor's coherent shifts determine the source shift isomorphisms, including the
quadratic sign required to turn the two-variable sign rule into ordinary shift coherence.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped Pretriangulated.Opposite

noncomputable section

universe u v

namespace CategoryTheory.MonoidalClosed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]
variable [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A fixed left tensor factor supplies the shift compatibility of its internal-Hom right adjoint.
The hypothesis is deliberately factor-local, so a category may support exactness only for a
specified class of tensor factors. -/
@[stacks 08JC "internal-Hom target-variable shift owner"]
noncomputable instance ihom_commShift_of_tensorLeft (K : C)
    [hK : (tensorLeft K).CommShift ℤ] :
    (ihom K).CommShift ℤ :=
  (ihom.adjunction K).rightAdjointCommShift ℤ

end CategoryTheory.MonoidalClosed
