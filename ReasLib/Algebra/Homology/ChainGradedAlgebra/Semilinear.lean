/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.Equiv.Basic
public import ReasLib.Algebra.Homology.ChainGradedAlgebra.Derivation

/-!
# Semilinear equivalences of chain-graded algebras

A ring equivalence permits homogeneous pieces over different scalar rings to be compared by
semilinear equivalences.  This file bundles multiplicative degreewise comparisons and transports
homogeneous maps, derivations, predifferentials, and closedness by conjugation.
-/

@[expose] public section

noncomputable section

universe u v w x

namespace ChainGradedAlgebra

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

-- Registering this constructor globally gives arbitrary ring equivalences competing inverse-pair
-- paths and can make semilinear instance search loop. This support leaf needs it only while
-- elaborating maps over one explicit `RingEquiv`; the resulting API carries no instance argument,
-- so consumers do not need another local registration.
attribute [local instance] RingHomInvPair.of_ringEquiv

/-- A multiplicative degreewise semilinear equivalence of chain-graded algebras over equivalent
scalar rings. -/
@[stacks 09PS "semilinear equivalence of chain-graded algebras"]
structure SemilinearEquiv (e : R ≃+* S) (A : ChainGradedAlgebra.{u, w} R)
    (B : ChainGradedAlgebra.{v, x} S) where
  /-- The semilinear equivalence on each homogeneous piece. -/
  map (i : ℤ) : A.X i ≃ₛₗ[RingHomClass.toRingHom e] B.X i
  /-- The degreewise equivalence preserves the homogeneous unit. -/
  map_one : map 0 A.one = B.one
  /-- The degreewise equivalence preserves homogeneous multiplication. -/
  map_mul (i j : ℤ) (a : A.X i) (b : A.X j) :
    map (i + j) (A.mul i j a b) = B.mul i j (map i a) (map j b)

namespace SemilinearEquiv

variable {e : R ≃+* S} {A : ChainGradedAlgebra.{u, w} R}
variable {B : ChainGradedAlgebra.{v, x} S}

/-- A semilinear graded-algebra equivalence acts degreewise. -/
instance instCoeFun : CoeFun (SemilinearEquiv e A B)
    (fun _ ↦ ∀ i : ℤ, A.X i → B.X i) where
  coe E := fun i x ↦ E.map i x

end SemilinearEquiv

end ChainGradedAlgebra
