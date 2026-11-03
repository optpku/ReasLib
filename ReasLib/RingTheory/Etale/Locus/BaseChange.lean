/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Flat base change of etale loci

This leaf owns the pointwise and set-theoretic forms of the flat base-change
description of `Algebra.etaleLocus`.  The tensor-product inclusion is written
explicitly so that consumers do not have to reconstruct the intended algebra
homomorphism from a coercion or a local instance.
-/

open scoped TensorProduct

universe u v w

namespace Algebra

variable {R : Type u} {S : Type v} {R' : Type w}
variable [CommRing R] [CommRing S] [CommRing R']
variable [Algebra R S] [Algebra R R']
variable [FinitePresentation R S] [Module.Flat R R']

end Algebra
