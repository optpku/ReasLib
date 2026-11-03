/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Algebra.TensorProduct.Noetherian
public import ReasLib.RingTheory.Algebra.TensorProduct.PrimeSpectrum
public import ReasLib.RingTheory.CohenMacaulay.Module.Local

@[expose] public section

/-!
# Cohen--Macaulay Local Rings under Field Extension

This leaf compares the Cohen--Macaulay self-module condition at corresponding primes after
tensoring along a field extension, under either finite-type or essentially-finite-type
hypotheses.
-/

open Algebra.TensorProduct
open scoped TensorProduct

universe u v w

namespace Module.CohenMacaulay.FieldExtension

variable {k : Type u} [Field k]
variable {K : Type v} [Field K] [Algebra k K]
variable {S : Type w} [CommRing S] [Algebra k S]

namespace FiniteType

/- Mathlib cannot register finite-type Noetherianity as an instance because the
base `k` is not recoverable from `S`.  The optional `hS` arguments below default
to the canonical theorem, avoid global instance search, and still permit an
explicit defeq-compatible choice when a downstream construction needs one. -/

end FiniteType

namespace EssFiniteType

end EssFiniteType

end Module.CohenMacaulay.FieldExtension
