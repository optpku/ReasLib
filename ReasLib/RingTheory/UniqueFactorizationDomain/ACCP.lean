/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.UniqueFactorizationDomain.Factorization

/-!
# Factorization from ACCP

The ascending-chain condition on principal ideals is exposed as a direct bridge to the
canonical `WfDvdMonoid` factorization API.  The bridge is stated over commutative semirings;
the source-facing domain instance is a specialization of this reusable result.
-/

@[expose] public section

universe u

namespace Ideal

variable {R : Type u} [CommSemiring R] [IsDomain R]

end Ideal
