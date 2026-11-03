/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import ReasLib.RingTheory.FiniteFree
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Monic linear factors

Reusable root-factor and finite-free root-adjunction statements for monic polynomials. The
extension, root, and complementary factor in 0530 are genuinely noncanonical existence data;
finite freeness itself is recorded by the shared ring-map predicate `RingHom.FiniteFree`.

@stack 052Z
@stack 0530
-/

universe u

namespace Polynomial.Monic

variable {R : Type u} [CommRing R]

-- Proof strategy: take `q = p /ₘ (X - C a)`, use
-- `Polynomial.mul_divByMonic_eq_iff_isRoot`, and recover monicity with
-- `Polynomial.Monic.of_mul_monic_left`.

-- Proof strategy: take `S = AdjoinRoot p` and `a = AdjoinRoot.root p`, install
-- `hp.finite_adjoinRoot` and `hp.free_adjoinRoot`, package them through
-- `RingHom.finiteFree_algebraMap`, then apply `exists_eq_X_sub_C_mul_of_isRoot` to
-- `AdjoinRoot.isRoot_root p`.

end Polynomial.Monic
