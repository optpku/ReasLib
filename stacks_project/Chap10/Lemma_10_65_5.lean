/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.RingTheory.Ideal.AssociatedPrime.BaseChange.Flat.Contraction
public import stacks_project.Chap10.Lemma_10_65_3
import StacksCheckRecall

/-!
@stack 05C2
-/

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open TensorProduct.AlgebraTensorModule
open scoped TensorProduct Algebra.TensorProduct.Right

universe u v w x

section

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S] [Algebra R S]
variable {M : Type w} [AddCommGroup M] [Module R M]
variable {N : Type x} [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

/- Domain triage:
* primary domain: associated primes under flat base change along `R → S`;
* source-facing layer: the chapter owner `relativeAssassin R S N` together with the textbook
  exact-annihilator set `associatedPrimesOfModule`;
* core/canonical layer: mathlib's Noetherian owner `associatedPrimes`;
* bridge/view: the contraction description of the fiberwise union coming from Lemma 10.65.1 and
  Remark 10.18.5.

This item stays at the source-facing layer. The Noetherian equality is stated for
`associatedPrimesOfModule`, and any owner-form restatement via `associatedPrimes` belongs in a
later bridge file.
-/

-- Proof sketch: rewrite the fiberwise union from the source as
-- `relativeAssassin R S N ∩ {q | q.asIdeal.under R ∈ associatedPrimesOfModule R M}` using
-- Lemma 10.65.1 together with the fiber-spectrum identification from Remark 10.18.5, then apply
-- Lemma 10.65.3(1) to the contracted prime quotient modules `N / pN`.

-- Proof sketch: combine the source-facing inclusion above with the Noetherian converse furnished
-- by Lemma 10.65.3(2), again rewriting the fiberwise union through the contraction description
-- from Lemma 10.65.1 and Remark 10.18.5.

end
