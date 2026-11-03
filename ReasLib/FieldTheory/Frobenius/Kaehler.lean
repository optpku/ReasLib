/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Frobenius.Compositum
public import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Frobenius composita and Kähler differentials

@stack 07P2

This leaf isolates the generation criterion underlying the differential characterization of a
p-basis. It depends on the Frobenius compositum and the universal derivation, but not on the
p-independence predicate.
-/

@[expose] public section

universe u v w

namespace FieldExtension.Frobenius.Kaehler

open KaehlerDifferential

variable (p : ℕ) (k : Type u) {K : Type v}
variable [Field k] [Field K] [Algebra k K] [Fact p.Prime] [CharP K p]
variable {ι : Type w}

/- Proof strategy: obtain the exponent-one purely inseparable structure from
`FieldExtension.Frobenius.isPurelyInseparable_of_subfield_le L hF`.  A dedicated derivation argument
shows that any nontrivial element of this extension contributes a nonzero relative differential;
`hΩ` therefore forces the algebra map from `L` to be surjective and hence `L = ⊤`.  This avoids the
false generic implication from vanishing differentials to separability without finite type. -/

/- Proof strategy: for the forward implication, close differential-span membership under the field
operations generating the adjoin and use `KaehlerDifferential.span_range_derivation`. Conversely,
map to differentials over the generated intermediate field; the spanning hypothesis makes that
module trivial, then apply `eq_top_of_subfield_le_of_subsingleton`. -/

/- Proof strategy: apply the forward direction of `adjoin_eq_top_iff_span_eq_top`. -/

/- Proof strategy: apply the reverse direction of `adjoin_eq_top_iff_span_eq_top`. -/

end FieldExtension.Frobenius.Kaehler
