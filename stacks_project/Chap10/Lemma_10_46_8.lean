/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.Fiber.PurelyInseparable
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.46.8

The base-change assertion is a reusable property of a ring homomorphism, not a
chapter-local proof package.  Its owner is
`RingHom.ResidueField.MapsPurelyInseparable.BaseChange.injective_comap`.
The chapter entry is therefore a source-labelled recall block; consumers should
import the ReasLib leaf directly.

@stack 0BRB
-/

/- Lemma 10.46.8: injectivity on spectra and purely inseparable residue-field
extensions are stable under arbitrary tensor-product base change. -/

/- Fine-grained owners used by later base-change arguments. -/
@[stacks 0BRB "primewise residue-field predicate"]
#check @RingHom.ResidueField.IsPurelyInseparableAt

@[stacks 0BRB "all-primes residue-field predicate"]
#check @RingHom.ResidueField.MapsPurelyInseparable

@[stacks 0BRB "primewise projection"]
#check @RingHom.ResidueField.MapsPurelyInseparable.atPrime

