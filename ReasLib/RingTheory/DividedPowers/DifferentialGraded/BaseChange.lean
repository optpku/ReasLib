/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.DividedPowers.Derivation
public import ReasLib.RingTheory.DividedPowers.Extension
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Commutative.Category
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Nonnegative
public import ReasLib.Algebra.DirectSum.NonnegGradedAlgebra.Chain
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change of derivations and compatible divided powers

The chain-DGA layer records scalar extension degreewise, including multiplication, differential,
and divided-power formulas. The independent ideal-theoretic API under `Derivation` and
`DividedPowers.Extension` remains available as a lower-level specialization.
-/

@[expose] public section

noncomputable section

universe uR uR' uA

open scoped TensorProduct
open CategoryTheory

namespace Derivation

section

variable {R : Type uR} {R' : Type uR'} {A : Type uA}
variable [CommRing R] [CommRing R'] [CommRing A] [Algebra R A] [Algebra R R']

/-- The scalar extension of a derivation's underlying linear map to `R' ⊗[R] A`. -/
abbrev baseChangeLinearMap (d : Derivation R A A) :
    TensorProduct R R' A →ₗ[R'] TensorProduct R R' A :=
  LinearMap.baseChange R' (d : A →ₗ[R] A)

end

end Derivation

namespace DividedPowers

section

variable {R : Type uR} {R' : Type uR'} {A : Type uA}
variable [CommRing R] [CommRing R'] [CommRing A] [Algebra R A] [Algebra R R']
variable {I : Ideal A} {gamma : DividedPowers I}

/-- The canonical ring map from an algebra to its scalar extension. -/
abbrev baseChangeMap : A →+* TensorProduct R R' A :=
  (Algebra.TensorProduct.includeRight : A →ₐ[R] TensorProduct R R' A).toRingHom

end

end DividedPowers

namespace DividedPowerChainAlgebra

section

variable {R : Type uR} {R' : Type uR'}
variable [CommRing R] [CommRing R'] [Algebra R R']

namespace BaseChange

end BaseChange

end

end DividedPowerChainAlgebra
