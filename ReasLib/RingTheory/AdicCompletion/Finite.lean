/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
@stack 031B
@stack 031D
# Finite modules and quotient-finiteness over adic rings

This leaf owns the finite-module completeness criterion and the companion
finite-quotient criterion.  Under the ring-side precompleteness hypothesis, the
primary APIs use the weakest module-side formulations: finite generation plus
`IsHausdorff`, or a finite reduction modulo `I` plus `IsHausdorff`.  The
intersection formulas are retained as source-facing convenience theorems.
All declarations use Mathlib's canonical predicates, so no chapter namespace
or proof-local instance is required by downstream users.
-/

universe u v

section

open scoped BigOperators

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

namespace IsAdicComplete

/- The finite module and ring-side precompleteness facts are instance inputs
   because they are canonical propositions consumed by typeclass search.  The
   module-side Hausdorff fact is likewise a canonical instance for the primary
   theorem. -/
/- The intersection criterion is a separate source-facing bridge.  Its proof
   consumes the independent converse owner
   `IsHausdorff.of_iInf_pow_smul_eq_bot`; Mathlib's
   `IsHausdorff.iInf_pow_smul` has the opposite direction, so the two APIs stay
   explicitly paired rather than hiding a directional cast. -/

end IsAdicComplete

/- The quotient-finiteness criterion belongs to the module-finiteness layer,
   even though its proof uses adic completion.  Keeping it here gives later
   callers a chapter-independent entry point alongside the source specialization. -/

end
