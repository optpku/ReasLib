/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.Regular

/-!
# The divided-differential model of the Berthelot-Ogus eta operator

For a `ℤ`-indexed cochain complex on which multiplication by `f` is injective, this file models
the Berthelot-Ogus eta operator in coordinates.  Its degree-`i` term is

`{x : K.X i | K.d i (i + 1) x ∈ f • K.X (i + 1)}`,

and its differential sends `x` to the unique `y` such that `f • y = d x`.  This model is
independent of `i`, so it represents negative degrees faithfully and never replaces an integer
exponent by `Int.toNat`.
@stack 0F7P
-/

@[expose] public section

open CategoryTheory
open HomologicalComplex

noncomputable section

universe u v

namespace CochainComplex.BerthelotOgus.Int

variable {A : Type u} [CommRing A]

/-- The integer-cochain specialization of shape-independent termwise scalar regularity. -/
@[stacks 0F7P "termwise regular integer-indexed eta complexes"]
abbrev IsTermwiseTorsionFree (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) : Prop :=
  K.IsTermwiseSMulRegular f

/-- The canonical category of integer-indexed complexes on which multiplication by `f` is
degreewise injective. -/
@[stacks 0F7P "regular domain of the integer-indexed eta functor"]
abbrev Domain (f : A) :=
  HomologicalComplex.RegularDomain (c := ComplexShape.up ℤ) f

/-- The degree-`i` term in divided-differential coordinates: the elements whose differential is
divisible by `f`. -/
@[stacks 0F7P "divided-differential eta term"]
def term (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ) :
    Submodule A (K.X i) :=
  (LinearMap.range (LinearMap.lsmul A (K.X (i + 1)) f)).comap (K.d i (i + 1)).hom

end CochainComplex.BerthelotOgus.Int
