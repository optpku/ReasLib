/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Tor.Ideal.Flip
public import ReasLib.LinearAlgebra.Quotient.ULift
public import ReasLib.LinearAlgebra.Quotient.RestrictScalars
public import ReasLib.RingTheory.Flatness.Tor
public import ReasLib.RingTheory.Ideal.Tensor.Map
public import ReasLib.RingTheory.Ideal.Tensor.ULift

/-!
# Flatness Across Nilpotent Ideals

This leaf packages the tensor-injectivity form of nilpotent-thickening
flatness.  The same-universe `Tor` criterion stays in `Flatness.Tor`; this
leaf supplies its universe-polymorphic consequence by using the reusable
`ULift` transport API.
-/

@[expose] public section

universe u v w x

namespace Module.Flat.Nilpotent

open scoped TensorProduct

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

section

variable {S : Type v} [CommRing S] [Algebra R S]
variable {N : Type w} [AddCommGroup N] [Module R N]

end

section ExtendedIdeal

variable {S : Type v} [CommRing S] [Algebra R S]
variable {N : Type w} [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

end ExtendedIdeal

section Tower

variable {S : Type v} {S' : Type w} [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
variable {M : Type x} [AddCommGroup M] [Module S' M]

end Tower

end Module.Flat.Nilpotent
