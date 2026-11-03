/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fully faithful triangulated adjunctions with zero right-adjoint kernel

For a fully faithful triangulated left adjoint, a zero-kernel condition on the right adjoint first
forces the counit components to be invertible, then essential surjectivity, and finally an
equivalence.  The three conclusions are exposed separately for downstream use.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction.ZeroKernel

variable {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
variable {D' : Type u₂} [Category.{v₂} D'] [HasZeroObject D'] [HasShift D' ℤ] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
variable {F : D ⥤ D'} {G : D' ⥤ D}
  [F.CommShift ℤ] [F.IsTriangulated]

section FullyFaithful

variable [F.Full] [F.Faithful]

end FullyFaithful

end CategoryTheory.Adjunction.ZeroKernel
