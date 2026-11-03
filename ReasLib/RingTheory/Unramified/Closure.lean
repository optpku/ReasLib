/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
public import ReasLib.RingTheory.Unramified.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Closure properties of unramified algebras

Mathlib owns the finite-type predicate `Algebra.Unramified`.  This leaf adds
the closure and local-to-global API for ReasLib's finite-presentation
refinement `Algebra.GUnramified`.  The source-facing basic-open predicates
remain in `ReasLib.RingTheory.Unramified.Basic`.

@stack 00UV
-/

universe u v w x

open scoped TensorProduct

namespace Algebra

namespace Unramified

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Unramified

namespace GUnramified

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end GUnramified

end Algebra
