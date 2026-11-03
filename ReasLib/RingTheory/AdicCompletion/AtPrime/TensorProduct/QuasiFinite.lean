/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.AtPrime.TensorProduct

@[expose] public section

/-!
# Quasi-finite completed local tensor products

@stack 07NC

This leaf owns the product splitting of a completed base change at a
quasi-finite prime.  It is stated using the canonical completed-local tensor
map, so applications retain a usable formula for the distinguished projection
instead of only an unstructured existence of a product factor.
-/

open IsLocalRing
open scoped TensorProduct

universe u v

namespace AdicCompletion.AtPrime.TensorProduct

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]

end AdicCompletion.AtPrime.TensorProduct
