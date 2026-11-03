/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Smooth.Quotient
import StacksCheckRecall

@[expose] public section

/-!
# The conormal sequence in square-zero descent

The displayed sequence `10.138.12.1` is the source-facing specialization used in the proof of
Lemma 10.138.12.  Its reusable ingredients are the canonical conormal exact sequence and the
split-injection criterion for formal smoothness; this file only records the polynomial-presentation
bridge between those APIs.

@stack 031M
-/

open scoped TensorProduct
open Algebra.Extension

universe u v w

noncomputable section

variable {R : Type u} {S : Type v} {ι : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable (I : Ideal R)
variable [Algebra (MvPolynomial ι R) S] [IsScalarTower R (MvPolynomial ι R) S]

@[stacks 031M "split-injection criterion"]
#check @Algebra.Extension.formallySmooth_iff_split_injection

@[stacks 031M "right-exact conormal sequence"]
#check @KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange

@[stacks 031M "surjective differential map"]
#check @KaehlerDifferential.mapBaseChange_surjective
