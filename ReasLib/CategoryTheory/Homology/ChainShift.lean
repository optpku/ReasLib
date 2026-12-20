/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.CategoryTheory.Shift.Pullback
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Chain Complex Shift

@stack 011A

The canonical shift on `ChainComplex C ℤ`, obtained by pulling back the cochain-complex shift
along integer negation and transporting across `ChainComplex.cochainComplexEquivalence`.

Mathlib provides `CochainComplex.shiftFunctorObjXIso` but not the chain-complex analogue.
This module fills that gap with the degree-identification API for `K⟦k⟧` in the chain setting.
-/

@[expose] public section

open CategoryTheory HomologicalComplex

universe v u

namespace ChainComplex

noncomputable section

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- The cochain-complex category equipped with the integer shift pulled back along negation. -/
abbrev cochainShiftPullback :=
  PullbackShift (CochainComplex C ℤ) (negAddMonoidHom : ℤ →+ ℤ)

/-- Reindexing by integer negation identifies chain complexes with the pullback shift owner. -/
abbrev chainCochainEquiv : ChainComplex C ℤ ≌ cochainShiftPullback C :=
  ChainComplex.cochainComplexEquivalence C

/-- The canonical reindexing functor from chain complexes to cochain complexes. -/
abbrev chainToCochain : ChainComplex C ℤ ⥤ cochainShiftPullback C :=
  (chainCochainEquiv C).functor

/-- The inverse reindexing functor from cochain complexes to chain complexes. -/
abbrev cochainToChain : cochainShiftPullback C ⥤ ChainComplex C ℤ :=
  (chainCochainEquiv C).inverse

/-- The chain-complex shift transported from the cochain-complex shift along reindexing. -/
abbrev shiftFunctorAux (k : ℤ) : ChainComplex C ℤ ⥤ ChainComplex C ℤ :=
  chainToCochain C ⋙ shiftFunctor (cochainShiftPullback C) k ⋙ cochainToChain C

variable {C}

namespace Shift.MinusOne

end Shift.MinusOne

end

end ChainComplex
