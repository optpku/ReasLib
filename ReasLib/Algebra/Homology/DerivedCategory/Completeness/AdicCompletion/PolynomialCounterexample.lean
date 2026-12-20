/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Algebra
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.RingTheory.Ideal.Principal
import Mathlib.Tactic.CrossRefAttribute

/-!
# A derived-complete module that is not adically complete

For a prime `p`, substitution `X ↦ p * X` on `ℤ_[p][X]` extends to its ordinary `p`-adic
completion.  The cokernel is derived complete, but the explicit geometric-series class shows that
it is not ordinarily complete.

@stack 0G3F
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Polynomial
open scoped BigOperators

namespace PadicPolynomialCompletion

variable (p : ℕ) [Fact p.Prime]

local notation "Zp" => ℤ_[p]
local notation "ZpPoly" => Polynomial Zp
local notation "I" => principalIdeal (p : Zp)
local notation "ZpPolyHat" => AdicCompletion I ZpPoly

/-- The map on `p`-adic completions induced by polynomial substitution `X ↦ p * X`. -/
@[stacks 0G3F "completed polynomial substitution"]
abbrev substitution : ZpPolyHat →ₗ[Zp] ZpPolyHat :=
  (AdicCompletion.map I
    ((aeval (C (p : Zp) * X) : ZpPoly →ₐ[Zp] ZpPoly).toLinearMap)).restrictScalars Zp

/-- Example 15.94.4 (1) (Stacks `0G3F`): the counterexample module is the cokernel of the
completed substitution `X ↦ p * X`. -/
@[stacks 0G3F "(1), completed-substitution cokernel"]
abbrev substitutionCokernel : ModuleCat Zp :=
  cokernel (ModuleCat.ofHom (substitution p))

/-- The `n`th polynomial truncation of `1 + p * X + p ^ 2 * X ^ 2 + ⋯`. -/
@[stacks 0G3F "geometric-series polynomial truncation"]
abbrev geometricTruncation (n : ℕ) : ZpPoly :=
  ∑ i ∈ Finset.range n, C ((p : Zp) ^ i) * X ^ i

/-- The linear map to the `n`th adic quotient determined by the truncated geometric series. -/
@[stacks 0G3F "geometric-series adic quotient map"]
abbrev geometricToQuotient (n : ℕ) :
    Zp →ₗ[Zp] (ZpPoly ⧸ ((I ^ n) • (⊤ : Submodule Zp ZpPoly))) :=
  (Submodule.mkQ ((I ^ n) • (⊤ : Submodule Zp ZpPoly))).comp <|
    LinearMap.smulRight (LinearMap.id : Zp →ₗ[Zp] Zp) (geometricTruncation p n)

end PadicPolynomialCompletion
