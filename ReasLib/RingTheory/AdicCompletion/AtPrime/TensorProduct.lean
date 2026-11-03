/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.AtPrime.Relative

@[expose] public section

/-!
# Tensor maps into completed prime local rings

@stack 07NC

For an algebra map `R → S`, a prime `q` of `S`, and an `R`-algebra map
`A →ₐ[R] S`, this leaf packages the canonical map from the tensor product of
the completed base local ring with `A` to the completed local ring at `q`.
The relative completion algebra is an explicit owner: it depends on the
chosen local-ring map and is therefore not a global instance.
-/

open IsLocalRing
open scoped TensorProduct

universe u v w x

namespace AdicCompletion.AtPrime.TensorProduct

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]

variable {A : Type w} [CommRing A] [Algebra R A]

variable {B : Type x} [CommRing B] [Algebra R B]

end AdicCompletion.AtPrime.TensorProduct
