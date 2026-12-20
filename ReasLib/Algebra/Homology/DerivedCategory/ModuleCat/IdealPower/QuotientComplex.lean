/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Quotient
public import ReasLib.Algebra.Homology.HomologicalComplex.ModIdeal.Tensor
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Category.CommRingCat.IdealPower
public import ReasLib.CategoryTheory.Pro.Sequential.Isomorphism
public import ReasLib.CategoryTheory.Pro.Sequential.Shift
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived ideal-power tensor and quotient-complex systems

For a cochain complex `M` over a commutative ring `A`, this leaf owns both sides of the
comparison

`M ⊗ᴸ[A] (A ⧸ I ^ (n + 1))[0] ⟶ M / I ^ (n + 1) M`.

The zero-based sequential facade represents the positive exponents: stage `n` means exponent
`n + 1`.  The comparison map is concrete.  It is the two-variable derived-tensor counit followed
by the chain map which keeps the unique degree-zero summand and applies the standard
right-tensor/quotient equivalence.  Only compatibility and the pro-isomorphism theorem are proof
obligations; no stagewise isomorphism is asserted.

-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open ComplexShape
open Opposite

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IdealPower.QuotientComplex

variable {A : Type u} [CommRing A]

/-- The underlying `A`-module of the canonical positive quotient-ring stage
`CommRingCat.IdealPower.Positive.stage I n`.  This is a comparison model for the existing
ideal-power tower, not a new tower owner. -/
@[stacks 0G9M "positive ideal-power quotient-ring module"]
abbrev ringStage (I : Ideal A) (n : ℕ) : ModuleCat A :=
  ModuleCat.of A (CommRingCat.IdealPower.Positive.stage I n : Type u)

/-- The quotient-ring stage is canonically the regular-module stage of
`Ideal.PowerQuotient.positiveSystem`. -/
@[stacks 0G9M "quotient-ring and regular-module ideal-power stages"]
noncomputable def ringStageIso (I : Ideal A) (n : ℕ) :
    ringStage I n ≅
      Ideal.PowerQuotient.positiveStage I (ModuleCat.of A A) n :=
  ((TensorProduct.lid A (A ⧸ I ^ (n + 1))).symm ≪≫ₗ
    TensorProduct.tensorQuotEquivQuotSMul A (I ^ (n + 1))).toModuleIso

/-- The `A`-linear map underlying the canonical quotient-ring transition
`CommRingCat.IdealPower.Positive.step I n`. -/
@[stacks 0G9M "positive ideal-power quotient-ring module transition"]
noncomputable abbrev ringStep (I : Ideal A) (n : ℕ) :
    ringStage I (n + 1) ⟶ ringStage I n :=
  ModuleCat.ofHom
    ((Ideal.Quotient.factorₐ A
      (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))).toLinearMap)

/-- The degree-zero cochain model of the canonical positive quotient-ring stage. -/
@[stacks 0G9M "positive ideal-power quotient-ring complex"]
abbrev singleStage (I : Ideal A) (n : ℕ) : CochainComplex (ModuleCat A) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat A) (0 : ℤ)).obj
    (ringStage I n)

/-- Applying the degree-zero single-complex functor to `ringStageIso` identifies the ring-stage
model with the existing regular-module quotient stage. -/
@[stacks 0G9M "degree-zero quotient-ring and regular-module stages"]
noncomputable def singleStageIso (I : Ideal A) (n : ℕ) :
    singleStage I n ≅
      (CochainComplex.singleFunctor (ModuleCat A) (0 : ℤ)).obj
        (Ideal.PowerQuotient.positiveStage I (ModuleCat.of A A) n) :=
  (CochainComplex.singleFunctor (ModuleCat A) (0 : ℤ)).mapIso
    (ringStageIso I n)

/-- The cochain map between consecutive degree-zero quotient-ring stages. -/
@[stacks 0G9M "positive ideal-power quotient-ring complex transition"]
noncomputable abbrev singleStep (I : Ideal A) (n : ℕ) :
    singleStage I (n + 1) ⟶ singleStage I n :=
  (CochainComplex.singleFunctor (ModuleCat A) (0 : ℤ)).map
    (ringStep I n)

end CategoryTheory.DerivedCategory.IdealPower.QuotientComplex
