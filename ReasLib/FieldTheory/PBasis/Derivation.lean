/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.PBasis
public import ReasLib.FieldTheory.Frobenius.Derivation
import ReasLib.FieldTheory.PBasis.Existence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derivations dual to p-independent families

@stack 07P2

This leaf owns the derivation criterion for p-independence. Coefficient vanishing is supplied by
the neutral Frobenius derivation owner, while the forward construction may extend a p-independent
family to a p-basis. No Kähler differential module occurs in this API.
-/

@[expose] public section

universe u v w

namespace FieldExtension.PBasis

open FieldExtension.Frobenius

variable (p : ℕ) (k : Type u) {K : Type v}
variable [Field k] [Field K] [Algebra k K] [Fact p.Prime] [CharP K p]
variable {ι : Type w}

/- Proof strategy: choose a nontrivial restricted-monomial relation of minimal total exponent,
differentiate at a positive exponent using the corresponding dual derivation, note that derivations
kill the coefficients with `FieldExtension.Frobenius.Derivation.eq_zero_of_mem_compositum`, and
lower that exponent to contradict minimality. -/

/- Proof strategy: extend `x` to a p-basis with `exists_extension`, define the coordinate
derivation on the restricted-monomial basis, and restrict the resulting identities along the
embedding of the original family. -/

/- Proof strategy: collect `IsIndependent.exists_dual_derivation` for the forward implication and
apply `isIndependent_of_dual_derivations` for the reverse implication. -/

end FieldExtension.PBasis
