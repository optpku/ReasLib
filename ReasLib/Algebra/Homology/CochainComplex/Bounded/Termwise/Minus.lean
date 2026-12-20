/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-Above Complexes with a Termwise Object Property

This file owns the category of bounded-above cochain complexes whose terms satisfy an arbitrary
object property. Replacement and resolution constructions should import this neutral model
category rather than own another copy of it.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe v u

namespace CochainComplex.Minus

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A]

/-- The property that every term of a bounded-above cochain complex satisfies `P`. -/
@[stacks 05T7 "termwise object property on bounded-above complexes"]
def termsIn (P : ObjectProperty A) : ObjectProperty (Minus A) :=
  fun K ↦ ∀ n : ℤ, P (K.obj.X n)

/-- The bounded-above cochain complexes whose terms satisfy the object property `P`. -/
@[stacks 05T7 "bounded-above termwise-property complexes"]
abbrev TermsIn (P : ObjectProperty A) :=
  (termsIn P).FullSubcategory

namespace TermsIn

/-- A bounded-above termwise-`P` complex can be used as a bounded-above complex. -/
instance (P : ObjectProperty A) : CoeOut (TermsIn P) (Minus A) where
  coe K := K.obj

/-- A bounded-above termwise-`P` complex can be used as its underlying cochain complex. -/
instance (P : ObjectProperty A) : CoeOut (TermsIn P) (CochainComplex A ℤ) where
  coe K := K.obj.obj

/-- The inclusion of bounded-above termwise-`P` complexes into all cochain complexes. -/
abbrev ι (P : ObjectProperty A) : TermsIn P ⥤ CochainComplex A ℤ :=
  (termsIn P).ι ⋙ CochainComplex.Minus.ι A

end TermsIn

end CochainComplex.Minus

