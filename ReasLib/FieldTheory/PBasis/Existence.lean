/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.PBasis
import Mathlib.Order.Zorn
import Mathlib.Tactic.CrossRefAttribute

/-!
# Existence and extension of p-bases

@stack 07P2

The index of a p-basis is an implementation choice, so the public surface exposes extension and
existence propositions rather than a chosen family or a witness package.
-/

@[expose] public section

universe u v w

namespace FieldExtension.PBasis

section Extension

variable (p : ℕ) (k : Type u) {K : Type v}
variable [Field k] [Field K] [Algebra k K] [Fact p.Prime] [CharP K p]
variable {ι : Type w}

/- Proof strategy: use a Zorn maximality argument for p-independent families and the
`adjoin_eq_top` criterion for maximality; keep the extension index as explicit data. -/

end Extension

section Existence

variable (p : ℕ) (k : Type u) (K : Type v)
variable [Field k] [Field K] [Algebra k K] [Fact p.Prime] [CharP K p]

/- Proof strategy: apply `exists_extension` to the empty family and lower the resulting index to
the universe of `K` using the standard cardinal bound for a family of field elements. -/

end Existence

end FieldExtension.PBasis
