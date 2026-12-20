/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.FiniteLength.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Additivity of the finite-length determinant line

This file constructs the determinant-line comparison attached to a short exact sequence of
finite-length modules. Its forward map concatenates a symbol in the left term with chosen lifts
of a symbol in the right term.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v

namespace Module.FiniteLengthDeterminant

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- The sequence in the middle term obtained by concatenating the image of a left-hand
determinant symbol with chosen lifts of a right-hand determinant symbol. -/
def exactSequence (S : ShortComplex (ModuleCat.{v} R))
    (h₁ : IsFiniteLength R S.X₁) (h₂ : IsFiniteLength R S.X₂)
    (h₃ : IsFiniteLength R S.X₃) (e₁ : Symbol R S.X₁ h₁)
    (e₃ : Symbol R S.X₃ h₃) : Fin (length R S.X₂ h₂) → S.X₂ :=
  fun i ↦
    if hi : i.val < length R S.X₁ h₁ then
      S.f.hom (e₁.1 ⟨i.val, hi⟩)
    else if hzero : length R S.X₃ h₃ = 0 then
      0
    else
      Function.invFun S.g.hom
        (e₃.1 (@Fin.ofNat (length R S.X₃ h₃) ⟨hzero⟩
          (i.val - length R S.X₁ h₁)))

end Module.FiniteLengthDeterminant
