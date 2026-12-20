/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.InverseSystem.Milnor

/-!
# Milnor Cochain Complexes of Sequential Inverse Systems

This leaf realizes the product-level Milnor difference map of a sequential inverse system as the
explicit two-term cochain complex concentrated in degrees `0` and `1`.  It is independent of any
derived-category construction.
@stack 07KW
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

noncomputable section

universe u v

namespace CategoryTheory.SequentialInverseSystem

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
  [HasCountableProducts C]

/-- The term in degree `n` of the two-term Milnor cochain complex of `K`: the product of the
stages in degrees `0` and `1`, and zero elsewhere. -/
noncomputable def milnorCochainTerm (K : SequentialInverseSystem C) (n : ℤ) : C :=
  if n = 0 ∨ n = 1 then ∏ᶜ K.family else 0

/-- The differential of the two-term Milnor cochain complex: it is the canonical difference map
in degree `0` and zero in every other degree. -/
noncomputable def milnorCochainDifferential
    (K : SequentialInverseSystem C) (n : ℤ) :
    milnorCochainTerm K n ⟶ milnorCochainTerm K (n + 1) :=
  if hn : n = 0 then
    eqToHom (by subst n; simp [milnorCochainTerm]) ≫
      K.milnorDifferenceMap ≫
        eqToHom (by subst n; simp [milnorCochainTerm])
  else 0

end CategoryTheory.SequentialInverseSystem
