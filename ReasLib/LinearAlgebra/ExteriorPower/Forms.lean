/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic

@[expose] public section

/-!
# Forms built from exterior powers

This file packages the degree-indexed family consisting of a base ring, a module, and its higher
exterior powers.  It is independent of a choice of differential or a scalar tower.  Since its
terms include both the base ring and exterior powers, the family keeps them in one universe rather
than exposing `ULift` in every degree.
-/

namespace exteriorPower

universe u v

/-- The degree-`p` term formed from a commutative ring `B` and a `B`-module `M`: degree `0` is
`B`, degree `1` is `M`, and degree `p + 2` is the corresponding exterior power of `M`. -/
@[stacks 07HY]
def form
    (B : Type u) [CommRing B]
    (M : Type u) [AddCommGroup M] [Module B M] : ℕ → Type u
  | 0 => B
  | 1 => M
  | p + 2 => ⋀[B]^(p + 2) M

namespace form

section

variable {B : Type u} [CommRing B]
variable {M : Type u} [AddCommGroup M] [Module B M]

/-- Every term of `exteriorPower.form B M` carries its canonical additive commutative group
structure. -/
@[reducible, instance]
def addCommGroup (p : ℕ) : AddCommGroup (form B M p) :=
  match p with
  | 0 => (inferInstance : AddCommGroup B)
  | 1 => (inferInstance : AddCommGroup M)
  | q + 2 => (inferInstance : AddCommGroup (⋀[B]^(q + 2) M))

/-- Every term of `exteriorPower.form B M` carries its canonical `B`-module structure. -/
@[reducible, instance]
def module (p : ℕ) : Module B (form B M p) :=
  match p with
  | 0 => (inferInstance : Module B B)
  | 1 => (inferInstance : Module B M)
  | q + 2 => (inferInstance : Module B (⋀[B]^(q + 2) M))

end

section

variable {A : Type v} [CommRing A]
variable {B : Type u} [CommRing B] [Algebra A B]
variable {M : Type u} [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]

/-- The `A`-module structure on a term of `exteriorPower.form B M` induced by a scalar tower.

This is deliberately not an instance: in degree one it preserves the caller's chosen `A`-module
structure on `M`, which need not be definitionally equal to `Module.compHom`. -/
abbrev moduleOfScalarTower (p : ℕ) : Module A (form B M p) :=
  match p with
  | 0 => (inferInstance : Module A B)
  | 1 => (inferInstance : Module A M)
  | _ + 2 => Module.compHom _ (algebraMap A B)

end

end form

namespace form

variable {B : Type u} [CommRing B]
variable {M : Type u} [AddCommGroup M] [Module B M]
variable {N : Type u} [AddCommGroup N] [Module B N]

/-- The degreewise map on `exteriorPower.form` induced by a `B`-linear map. It is the identity
in degree `0`, the given map in degree `1`, and the induced exterior-power map in higher degrees.
-/
noncomputable def map (f : M →ₗ[B] N) :
    ∀ p : ℕ, form B M p →ₗ[B] form B N p
  | 0 => LinearMap.id
  | 1 => f
  | p + 2 => exteriorPower.map (p + 2) f

variable {P : Type u} [AddCommGroup P] [Module B P]

end form

namespace form

section

variable {A : Type v} {B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {M : Type u} [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]
variable {N : Type u} [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]

/-- `A`-linear maps between exterior-form terms with their scalar-tower module structures fixed.

This owner prevents each consumer from independently selecting a module structure on the raw
carrier `form B M p`; degree one retains the supplied `A`-action on `M`. -/
abbrev Hom
    (A : Type v) [CommRing A]
    (B : Type u) [CommRing B] [Algebra A B]
    (M : Type u) [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]
    (N : Type u) [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
    (p q : ℕ) :=
  -- Local instance justification (defeq pin): preserve the fixed source degree action.
  letI : Module A (form B M p) := moduleOfScalarTower (A := A) (B := B) (M := M) p
  -- Local instance justification (defeq pin): preserve the fixed target degree action.
  letI : Module A (form B N q) := moduleOfScalarTower (A := A) (B := B) (M := N) q
  form B M p →ₗ[A] form B N q

/-- The kernel of a fixed-action exterior-form map.

The degree-dependent scalar action is selected inside this owner, so consumers can compare
kernels without rebuilding local `Module A` instances on the raw exterior-power carriers. -/
def ker {p q : ℕ} (f : Hom A B M N p q) :
    -- Local instance justification (defeq pin): preserve the fixed source degree action.
    letI : Module A (form B M p) := moduleOfScalarTower (A := A) (B := B) (M := M) p
    Submodule A (form B M p) :=
  -- Local instance justification (defeq pin): preserve the fixed source degree action.
  letI : Module A (form B M p) := moduleOfScalarTower (A := A) (B := B) (M := M) p
  -- Local instance justification (defeq pin): preserve the fixed target degree action.
  letI : Module A (form B N q) := moduleOfScalarTower (A := A) (B := B) (M := N) q
  let f' : form B M p →ₗ[A] form B N q := f
  LinearMap.ker f'

/-- The range of a fixed-action exterior-form map.

The degree-dependent scalar action is selected inside this owner, so consumers can compare
ranges without rebuilding local `Module A` instances on the raw exterior-power carriers. -/
def range {p q : ℕ} (f : Hom A B M N p q) :
    -- Local instance justification (defeq pin): preserve the fixed target degree action.
    letI : Module A (form B N q) := moduleOfScalarTower (A := A) (B := B) (M := N) q
    Submodule A (form B N q) :=
  -- Local instance justification (defeq pin): preserve the fixed source degree action.
  letI : Module A (form B M p) := moduleOfScalarTower (A := A) (B := B) (M := M) p
  -- Local instance justification (defeq pin): preserve the fixed target degree action.
  letI : Module A (form B N q) := moduleOfScalarTower (A := A) (B := B) (M := N) q
  let f' : form B M p →ₗ[A] form B N q := f
  LinearMap.range f'

variable {P : Type u} [AddCommGroup P] [Module B P] [Module A P] [IsScalarTower A B P]

end

end form

end exteriorPower
