/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.Algebra.Category.CommRingCat.IdealPower
import Mathlib.Tactic.CrossRefAttribute

/-!
# Constant sheaves of ideal-power quotients

This file constructs the inverse systems of constant module and commutative
ring sheaves associated to the quotients `R / I ^ n`.  The two views share the
same explicit quotient transition maps and are independent of any geometric
realization of the site.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {R : Type w} [CommRing R]

section Module

variable (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]

/-- The `n`th quotient `R / I ^ n`, regarded as an `R`-module. -/
abbrev idealPowerQuotientSequence (I : Ideal R) (n : ℕ) : ModuleCat.{w} R :=
  ModuleCat.of R (R ⧸ I ^ n)

/-- The transition map `R / I ^ (n + 1) ⟶ R / I ^ n` in the module
ideal-power tower. -/
abbrev idealPowerQuotientTransition (I : Ideal R) (n : ℕ) :
    idealPowerQuotientSequence I (n + 1) ⟶ idealPowerQuotientSequence I n :=
  ModuleCat.ofHom
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (Nat.le_succ n))).toLinearMap

/-- The inverse system `n ↦ R / I ^ n` in `ModuleCat R`. -/
abbrev idealPowerQuotientSystem (I : Ideal R) : ℕᵒᵖ ⥤ ModuleCat.{w} R :=
  Functor.ofOpSequence (idealPowerQuotientTransition I)

/-- The inverse system of constant module sheaves with values `R / I ^ n`. -/
@[stacks 093M "module quotient tower"]
abbrev constantIdealPowerQuotientSheafSystem (I : Ideal R) :
    ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{w} R) :=
  idealPowerQuotientSystem I ⋙ constantSheaf J (ModuleCat.{w} R)

/-- The constant module sheaf with value `R / I`. -/
abbrev constantIdealQuotientSheaf (I : Ideal R) : Sheaf J (ModuleCat.{w} R) :=
  (constantIdealPowerQuotientSheafSystem J I).obj (op 1)

end Module

section CommRing

variable (J : GrothendieckTopology C) [HasWeakSheafify J CommRingCat.{w}]

/-- The `n`th quotient `R / I ^ n`, retaining its commutative ring
structure. -/
abbrev idealPowerQuotientRing (I : Ideal R) (n : ℕ) : CommRingCat.{w} :=
  CommRingCat.IdealPower.stage I n

/-- The transition map `R / I ^ (n + 1) ⟶ R / I ^ n` as a commutative
ring homomorphism. -/
abbrev idealPowerQuotientRingTransition (I : Ideal R) (n : ℕ) :
    idealPowerQuotientRing I (n + 1) ⟶ idealPowerQuotientRing I n :=
  CommRingCat.IdealPower.step I n

/-- The inverse system `n ↦ R / I ^ n` in commutative rings. -/
abbrev idealPowerQuotientRingSystem (I : Ideal R) : ℕᵒᵖ ⥤ CommRingCat.{w} :=
  CommRingCat.IdealPower.system I

/-- The inverse system of constant commutative ring sheaves with values `R / I ^ n`. -/
@[stacks 093M "commutative ring quotient tower"]
abbrev constantIdealPowerQuotientRingSheafSystem (I : Ideal R) :
    ℕᵒᵖ ⥤ Sheaf J CommRingCat.{w} :=
  idealPowerQuotientRingSystem I ⋙ constantSheaf J CommRingCat.{w}

/-- The constant commutative ring sheaf with value `R / I`. -/
abbrev constantIdealQuotientRingSheaf (I : Ideal R) : Sheaf J CommRingCat.{w} :=
  (constantIdealPowerQuotientRingSheafSystem J I).obj (op 1)

end CommRing

namespace ConstantSheaf.IdealPower

/-- The `n`th ideal subquotient `I / I ^ n`, with `I ^ n` understood
inside `I` by pullback along the inclusion `I ⟶ R`.  At `n = 0` this is the
zero module. -/
abbrev subquotient (I : Ideal R) (n : ℕ) : ModuleCat.{w} R :=
  ModuleCat.of R (I ⧸ Submodule.comap I.subtype (I ^ n))

variable (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]

end ConstantSheaf.IdealPower

end CategoryTheory
