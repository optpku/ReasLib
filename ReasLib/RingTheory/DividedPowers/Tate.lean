/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Augmentation
public import Mathlib.RingTheory.DividedPowers.Basic

/-!
# Tate resolutions

This file connects chain differential graded algebras with the reusable divided-power API on
strictly graded-commutative nonnegative algebras.  A graded divided-power polynomial presentation
is characterized by its mapping property, so odd generators have exterior behavior and positive
even generators have divided-power behavior without imposing an ordinary commutative-ring
structure on the total graded object.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

universe u v w x y z

namespace ChainDGAlgebra

variable {R : Type u} [CommRing R]

/-- A chain DGA has canonical base ring in degree zero when its structural scalar map is a
bijection onto the degree-zero piece. -/
@[stacks 09PN "degree zero of a Tate chain DGA is its base ring"]
def DegreeZeroIsBase (A : ChainDGAlgebra.{u, v} R) : Prop :=
  Function.Bijective A.nonnegativeAlgebraMap

end ChainDGAlgebra

namespace DividedPowerChainAlgebra.Hom

variable {R : Type u} [CommRing R]

end DividedPowerChainAlgebra.Hom

namespace DividedPowerGradedAlgebra.FreePresentation

variable {R : Type u} [CommRing R]

variable {generators : ℕ → Type w}

end DividedPowerGradedAlgebra.FreePresentation

/-- The graded generator family of a Tate algebra: `J` in degree zero and `V n` in every positive
degree `n`. -/
@[stacks 09PN "Tate generator indexing"]
def TateGenerators (J : Type v) (V : ℕ+ → Type v) : ℕ → Type v
  | 0 => J
  | n + 1 => V ⟨n + 1, Nat.succ_pos n⟩

namespace TateResolution

section Positive

variable {R : Type u} {S : Type w} [CommRing R] [CommRing S] [Algebra R S]

/-- Reindex a polynomial presentation with no degree-zero variables by the universe lift of the
empty index type. -/
@[stacks 09PN "universe lift of an empty polynomial presentation"]
def liftEmptyPresentation (pi0 : MvPolynomial Empty R →ₐ[R] S) :
    MvPolynomial (ULift.{x, 0} Empty) R →ₐ[R] S :=
  pi0.comp (MvPolynomial.renameEquiv R
    (Equiv.ulift : ULift.{x, 0} Empty ≃ Empty)).toAlgHom

end Positive

section Model

variable {R : Type u} {S : Type w} [CommRing R] [CommRing S] [Algebra R S]
variable {J : Type v} {pi0 : MvPolynomial J R →ₐ[R] S}

end Model

section Existence

variable {R : Type u} {S : Type w} {J : Type v}
  [CommRing R] [CommRing S] [Algebra R S]

end Existence

section FiniteExistence

variable {R : Type u} {S : Type w} [CommRing R] [CommRing S] [Algebra R S]
variable {J : Type v}

end FiniteExistence

variable {R : Type u} {S : Type w} [CommRing R] [CommRing S] [Algebra R S]
variable {J : Type v} {pi0 : MvPolynomial J R →ₐ[R] S}

namespace Hom

variable {T U : Type w} [CommRing T] [CommRing U] [Algebra R T] [Algebra R U]
variable {K : Type x} {L : Type y}
variable {pi0' : MvPolynomial K R →ₐ[R] T}
variable {pi0'' : MvPolynomial L R →ₐ[R] U}

variable {sigma : S →ₐ[R] T} {tau : T →ₐ[R] U}

end Hom

end TateResolution
