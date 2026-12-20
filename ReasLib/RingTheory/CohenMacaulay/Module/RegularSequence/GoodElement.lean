/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.CohenMacaulay.Module
public import ReasLib.RingTheory.Depth.Exact
public import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
import Mathlib.Algebra.Homology.LocalCohomology
import ReasLib.Algebra.Module.IdealPower.Predicate
import Mathlib.RingTheory.Regular.Category
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Embedded

@[expose] public section

/-!
# Good elements for Cohen--Macaulay modules

@stack 00N4

The predicate records the support dimensions of all prefix quotients.  Its
three consequences are kept separate so downstream code can consume only the
regularity, quotient, or shortened-sequence conclusion it needs.
-/

open scoped ENat Pointwise

universe u v

namespace Module

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- An element is good with respect to `M` and `fs` when it lies in the
maximal ideal and gives the prescribed support dimension on every prefix
quotient. -/
@[stacks 00N4 "good element predicate"]
def IsGoodWithRespectTo
    (M : Type v) [AddCommGroup M] [Module R M] (g : R) (fs : List R) : Prop :=
  g ∈ IsLocalRing.maximalIdeal R ∧
    0 < fs.length ∧
      ∀ i : Fin fs.length,
        Module.supportDim R
            (QuotSMulTop g
              (M ⧸ (Ideal.ofList (fs.take i) • (⊤ : Submodule R M)))) =
          ((fs.length - i - 1 : ℕ) : WithBot ℕ∞)

namespace IsGoodWithRespectTo

variable {M : Type v} [AddCommGroup M] [Module R M]
variable [Module.CohenMacaulay R M] {g : R} {fs : List R}

end IsGoodWithRespectTo

end Module
