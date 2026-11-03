/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Elementary consequences of algebra epimorphisms

This leaf owns the universal mapping and base-change consequences of
`Algebra.IsEpi`. It is independent of a chosen presentation, fiber, or
localization, so downstream files can import it directly.

@stack 04VQ
@stack 04VU
@stack 04VV
@stack 04W0
-/

open scoped TensorProduct

universe u v w

namespace Algebra.IsEpi

variable {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S] [Algebra R S]

end Algebra.IsEpi

namespace Algebra.IsEpi

section FaithfullyFlat

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end FaithfullyFlat

section Field

variable {k : Type u} {S : Type v} [Field k] [CommRing S] [Algebra k S]

end Field

section Cardinality

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Cardinality

end Algebra.IsEpi
