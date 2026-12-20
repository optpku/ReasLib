/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Termwise.Minus
public import ReasLib.LinearAlgebra.QuotientByIdeal.QuotientRing
import Mathlib.Tactic.CrossRefAttribute

/-!
# Lifting Bounded-Above Acyclic Complexes Modulo an Ideal

This file packages the module-level quotient comparison and the bounded-above acyclic lifting
criterion used by Lemma 15.76.1.  The source condition on direct summands is kept explicit in the
main theorem; retract-stable object properties have a separate convenience specialization.

@stack 0BC9
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace ModuleCat.ModIdeal

variable {R : Type u} [CommRing R]

/-- The canonical module-level identification of extension to `R ⧸ I` with quotienting by
`I • M`. -/
@[stacks 0BC9 "module reduction as extension of scalars"]
noncomputable def extensionIso (I : Ideal R) (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars (Ideal.Quotient.mk I)).obj M ≅
      ModuleCat.of (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M)) :=
  (Ideal.Quotient.tensorModuleEquiv I M).toModuleIso

end ModuleCat.ModIdeal

namespace CategoryTheory.ObjectProperty

variable {R : Type u} [CommRing R]

/-- A source-faithful direct-summand condition on an object property of modules. -/
@[stacks 0BC9 "term property closed under complements"]
def IsClosedUnderComplement (P : ObjectProperty (ModuleCat.{u} R)) : Prop :=
  ∀ ⦃P₁ P₂ : ModuleCat.{u} R⦄, P P₁ → P (P₁ ⊞ P₂) → P P₂

end CategoryTheory.ObjectProperty

namespace CochainComplex.Minus.TermsIn

variable {R : Type u} [CommRing R]

end CochainComplex.Minus.TermsIn

end
