/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RestrictedPowerSeries.Regular
import StacksCheckRecall

/-!
# Regularity of restricted power series after quotient by a rig-closed prime
-/

@[expose] public section

universe u

open scoped TensorProduct

/- Lemma 88.14.12 (1): if `A` is an adic Noetherian topological ring and `p ⊂ A`
is a rig-closed prime, then for every `n ≥ 1` the ring map
`A ⧸ p →+* RestrictedPowerSeries (Fin n) A ⊗[A] (A ⧸ p)`, identified in the
source with `A ⧸ p → (A ⧸ p){x₁, …, xₙ}`, is regular. -/

/- Lemma 88.14.12 (2): in particular, `p.Fiber (RestrictedPowerSeries (Fin n) A)`,
the algebra `κ(p) ⊗[A] RestrictedPowerSeries (Fin n) A` identified in the source
with `RestrictedPowerSeries (Fin n) A ⊗[A] κ(p)` up to `TensorProduct.comm`, is
geometrically regular over `κ(p)`. -/

