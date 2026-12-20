/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Square
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.RingTheory.Pullback.Surjective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change from a surjective ring pullback

Starting from `B' = B ×_A A'` and a map `B' → D'`, this leaf owns the
three tensor-product base changes `D`, `C'`, and `C`, their commutative
square, and the induced functor between module categories.

@stack 08KK
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.CategoricalPullback
open CategoricalPullback.CatCommSqOver
open scoped TensorProduct

universe u

noncomputable section

variable {B A A' Dp : Type u}
variable [CommRing B] [CommRing A] [CommRing A'] [CommRing Dp]

/-- Situation 15.7.1: a surjective pullback square of rings together with
the ring map `B' → D'` to be base changed. -/
@[stacks 08KK "fiber-product base-change situation"]
structure FiberProductBaseChangeSituation
    extends SurjectiveRingPullbackSituation B A A' where
  /-- The map `B' → D'` used for base change. -/
  bprimeToDp : toSurjectiveRingPullbackSituation.Bprime →+* Dp

namespace FiberProductBaseChangeSituation

local notation "Situation" => @FiberProductBaseChangeSituation B A A' Dp _ _ _ _

/-- The chosen map `B' → D'` supplies the canonical algebra structure on
`D'`. -/
@[stacks 08KK "algebra structure on the chosen target"]
instance instAlgebraBprimeDp (S : Situation) : Algebra S.Bprime Dp :=
  S.bprimeToDp.toAlgebra

/-- The first pullback projection supplies the canonical `B'`-algebra
structure on `B`. -/
@[stacks 08KK "algebra structure from the first pullback projection"]
instance instAlgebraBprimeB (S : Situation) : Algebra S.Bprime B :=
  S.bprimeToB.toAlgebra

/-- The second pullback projection supplies the canonical `B'`-algebra
structure on `A'`. -/
@[stacks 08KK "algebra structure from the second pullback projection"]
instance instAlgebraBprimeAprime (S : Situation) : Algebra S.Bprime A' :=
  S.bprimeToAprime.toAlgebra

/-- The composite through `A'` supplies the canonical `B'`-algebra
structure on `A`. -/
@[stacks 08KK "algebra structure on the common base-change target"]
instance instAlgebraBprimeA (S : Situation) : Algebra S.Bprime A :=
  (S.fromAprime.comp S.bprimeToAprime).toAlgebra

/-- The first base change `D = D' ⊗[B'] B`. -/
@[stacks 08KK "first tensor-product base change"]
abbrev D (S : Situation) : Type u :=
  Dp ⊗[S.Bprime] B

/-- The second base change `C' = D' ⊗[B'] A'`. -/
@[stacks 08KK "second tensor-product base change"]
abbrev CPrime (S : Situation) : Type u :=
  Dp ⊗[S.Bprime] A'

/-- The common base change `C = D' ⊗[B'] A`. -/
@[stacks 08KK "common tensor-product base change"]
abbrev C (S : Situation) : Type u :=
  Dp ⊗[S.Bprime] A

/-- The right tensor factor supplies the canonical `B`-algebra structure on
`D`. -/
@[stacks 08KK "algebra structure on the first tensor base change"]
noncomputable instance instAlgebraD (S : Situation) : Algebra B S.D :=
  Algebra.TensorProduct.rightAlgebra

/-- The right tensor factor supplies the canonical `A'`-algebra structure
on `C'`. -/
@[stacks 08KK "algebra structure on the second tensor base change"]
noncomputable instance instAlgebraCPrime (S : Situation) : Algebra A' S.CPrime :=
  Algebra.TensorProduct.rightAlgebra

/-- The left inclusion `D' → D' ⊗[B'] B`. -/
@[stacks 08KK "left inclusion into the first tensor base change"]
abbrev dprimeToD (S : Situation) : Dp →+* S.D :=
  (Algebra.TensorProduct.includeLeft : Dp →ₐ[S.Bprime] S.D).toRingHom

/-- The left inclusion `D' → D' ⊗[B'] A'`. -/
@[stacks 08KK "left inclusion into the second tensor base change"]
abbrev dprimeToCPrime (S : Situation) : Dp →+* S.CPrime :=
  (Algebra.TensorProduct.includeLeft : Dp →ₐ[S.Bprime] S.CPrime).toRingHom

/-- The right inclusion `B → D' ⊗[B'] B`. -/
@[stacks 08KK "right inclusion into the first tensor base change"]
abbrev bToD (S : Situation) : B →+* S.D :=
  (Algebra.TensorProduct.includeRight : B →ₐ[S.Bprime] S.D).toRingHom

/-- The right inclusion `A' → D' ⊗[B'] A'`. -/
@[stacks 08KK "right inclusion into the second tensor base change"]
abbrev aprimeToCPrime (S : Situation) : A' →+* S.CPrime :=
  (Algebra.TensorProduct.includeRight : A' →ₐ[S.Bprime] S.CPrime).toRingHom

end FiberProductBaseChangeSituation
