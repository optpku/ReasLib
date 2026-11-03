/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Valuation subrings in algebraic field extensions

@stack 0AAV

This leaf records the contraction criterion for valuation subrings along an
algebraic extension of fields.  The contracted valuation subring itself is the
canonical `ValuationSubring.comap`; only the non-field conclusion needs an
additional theorem.
-/

@[expose] public section

universe u v

namespace ValuationSubring

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

end ValuationSubring
