/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Extending semilinear maps on finite free modules

Given a semilinear map from a finite coordinate module over `R` to an
`S`-module, `LinearMap.extendPi` constructs an `S`-linear map from the
corresponding coordinate module over `S` by using the images of the standard
basis vectors. `LinearMap.extendPiAlong` uses the same construction for a target
that is a `T`-module, with its scalars restricted along a homomorphism `S →+* T`.
-/

@[expose] public section

universe u v w t

namespace LinearMap

variable {R : Type u} {S : Type v} {M : Type w} {ι : Type*}
variable [Semiring R] [CommSemiring S]
variable [AddCommMonoid M] [Module S M]

/-- Extend a semilinear map on a finite free `R`-module to an `S`-linear map on the corresponding
finite free `S`-module.  The image of each standard basis vector is inherited from the
semilinear map, so no auxiliary `R`-module structure on `M` is required. -/
@[stacks 052N "semilinear finite free extension"]
noncomputable def extendPi
    [Fintype ι] [DecidableEq ι]
    (σ : R →+* S) (τ : (ι → R) →ₛₗ[σ] M) :
    (ι → S) →ₗ[S] M :=
  (Pi.basisFun S ι).constr S (fun i ↦ τ (Pi.single i 1))

end LinearMap

namespace LinearMap

variable {R : Type u} {S : Type v} {T : Type t} {M : Type w} {ι : Type*}
variable [Semiring R] [CommSemiring S] [CommSemiring T]
variable [AddCommMonoid M] [Module T M]

/-- Semiring-generic compatibility form of finite-coordinate scalar transport.  For ring-valued
clients, prefer `LinearMap.RestrictScalars.extendPi`, whose bundled codomain records the
restriction of scalars without exposing this local module instance in the result type. -/
@[stacks 052N "semilinear finite free scalar transport"]
noncomputable def extendPiAlong
    [Fintype ι] [DecidableEq ι]
    (σ : R →+* T) (φ : S →+* T) (τ : (ι → R) →ₛₗ[σ] M) :
    letI : Module S M := Module.compHom M φ
    (ι → S) →ₗ[S] M := by
  letI : Module S M := Module.compHom M φ
  exact (Pi.basisFun S ι).constr S (fun i ↦ τ (Pi.single i 1))

end LinearMap
