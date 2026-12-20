/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.ChainGradedAlgebra.Derivation
public import ReasLib.Algebra.Homology.ChainGradedAlgebra.Hom
public import ReasLib.LinearAlgebra.Quotient.Descent

/-!
# Relative derivations of chain-graded algebras

A relative graded derivation along `q : A ⟶ B` is a homogeneous linear map from `A` to `B`
whose Leibniz rule uses the `A`-module structure on `B` induced by `q`.  This is the graded
counterpart of mathlib's `Derivation R A M` and is the correct owner for derivations before and
after descent through a surjective graded-algebra homomorphism.
-/

@[expose] public section

noncomputable section

universe u v

variable {R : Type u} [CommRing R]

namespace ChainGradedAlgebra

variable (A B : ChainGradedAlgebra.{u, v} R) (k : ℤ)

/-- A degree-`k` homogeneous linear map from one chain-graded algebra to another. -/
@[stacks 09PS "infrastructure: relative homogeneous maps"]
abbrev HomogeneousMapTo :=
  ∀ i : ℤ, A.X i →ₗ[R] B.X (i + k)

/-- The graded Leibniz predicate for a homogeneous map with values along a graded-algebra
homomorphism. -/
@[stacks 09PS "infrastructure: relative graded Leibniz rule"]
def SatisfiesLeibnizAlong {A B : ChainGradedAlgebra.{u, v} R}
    (q : Hom A B) (k : ℤ) (D : HomogeneousMapTo A B k) : Prop :=
  ∀ i j : ℤ, ∀ a : A.X i, ∀ b : A.X j,
    D (i + j) (A.mul i j a b) =
      B.reindex (add_right_comm i k j)
          (B.mul (i + k) j (D i a) (q j b)) +
        (k * i).negOnePow •
          B.reindex (add_assoc i j k).symm
            (B.mul i (j + k) (q i a) (D j b))

/-- A degree-`k` graded derivation with values along `q`. -/
@[stacks 09PS "infrastructure: derivations along graded homomorphisms"]
structure DerivationAlong {A B : ChainGradedAlgebra.{u, v} R}
    (q : Hom A B) (k : ℤ) where
  /-- The underlying degree-`k` homogeneous linear map. -/
  toHomogeneousMap : HomogeneousMapTo A B k
  /-- The relative graded Leibniz rule. -/
  leibniz : SatisfiesLeibnizAlong q k toHomogeneousMap

namespace DerivationAlong

variable {A B : ChainGradedAlgebra.{u, v} R} {q : Hom A B} {k : ℤ}

/-- A relative graded derivation acts on each homogeneous component. -/
instance instCoeFun : CoeFun (DerivationAlong q k)
    (fun _ ↦ ∀ i : ℤ, A.X i → B.X (i + k)) where
  coe D := fun i x ↦ toHomogeneousMap D i x

/-- The homogeneous endomorphism obtained by descending a relative derivation degreewise through
a surjective graded-algebra homomorphism. -/
@[stacks 09PS "infrastructure: descent of relative graded derivations"]
def descendMap (D : DerivationAlong q k)
    (hq : ∀ i, Function.Surjective (q.map i))
    (hker : ∀ i, LinearMap.ker (q.map i) ≤ LinearMap.ker (toHomogeneousMap D i)) :
    HomogeneousMap B k :=
  fun i ↦ LinearMap.descendOfSurjective (q.map i) (hq i)
    (toHomogeneousMap D i) (hker i)

end DerivationAlong

namespace Derivation

variable {A B : ChainGradedAlgebra.{u, v} R} {k : ℤ}

end Derivation

end ChainGradedAlgebra
