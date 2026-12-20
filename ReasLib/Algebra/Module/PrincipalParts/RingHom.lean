/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Linear.Yoneda
public import ReasLib.Algebra.Category.ModuleCat.DifferentialOperator
public import ReasLib.Algebra.Module.PrincipalParts.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Principal parts attached to an explicit ring homomorphism

The presentation-level principal-parts API is expressed using typeclass-supplied algebra and
module structures.  This file gives its reusable categorical interface: the ring map is an
explicit argument, modules are bundled in `ModuleCat`, and all scalar-action choices are confined
to this adapter.  Presheaf and sheaf constructions should use this interface rather than rebuild
the same noncanonical scalar towers objectwise.

@stack 09CK
@stack 09CL
@stack 09CN
-/

public section

open CategoryTheory

universe u

noncomputable section

namespace PrincipalParts.RingHom

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The canonical algebra structure selected by an explicit ring homomorphism.

This is a named support owner for the RingHom adapter.  It is deliberately not a global
instance: the endpoint rings alone do not determine which map `R →+* S` supplies the scalar
action. -/
@[expose, reducible, stacks 09CL "ring-hom algebra support"]
noncomputable def algebra (σ : R →+* S) : Algebra R S := σ.toAlgebra

/-- The source-ring module structure on a bundled target-ring module selected by `σ`. -/
@[expose, reducible, stacks 09CL "ring-hom module support"]
noncomputable def sourceModule (σ : R →+* S) (M : ModuleCat.{u} S) : Module R M :=
  Module.compHom M σ

/-- The `k`-th principal-parts module attached to an explicit ring homomorphism `σ : R →+* S`. -/
@[stacks 09CL "explicit ring-hom module"]
abbrev module (σ : R →+* S) (M : ModuleCat.{u} S) (k : ℕ) : ModuleCat.{u} S :=
  -- Local instance justification (instance diamond): `σ` determines this algebra and its
  -- restricted module action, while another map with the same endpoints need not agree.
  letI : Algebra R S := algebra σ
  letI : Module R M := sourceModule σ M
  letI : IsScalarTower R S M := IsScalarTower.of_compHom R S M
  ModuleCat.of S (PrincipalParts.module R S M k)

/-- The universal class of an element in principal parts attached to an explicit ring map. -/
abbrev universalClass (σ : R →+* S) (M : ModuleCat.{u} S) (k : ℕ) (m : M) :
    module σ M k :=
  -- Local instance justification (instance diamond): the explicit map `σ` is the unique scalar
  -- choice for this adapter call, but it is not coherent across all maps `R →+* S`.
  letI : Algebra R S := algebra σ
  letI : Module R M := sourceModule σ M
  letI : IsScalarTower R S M := IsScalarTower.of_compHom R S M
  PrincipalParts.universalDifferential (R := R) (S := S) (M := M) k m

/-- The universal differential as a morphism after restricting scalars along the explicit ring
map. -/
noncomputable def universalDifferential (σ : R →+* S) (M : ModuleCat.{u} S) (k : ℕ) :
    (ModuleCat.restrictScalars σ).obj M ⟶
      (ModuleCat.restrictScalars σ).obj (module σ M k) :=
  -- Local instance justification (instance diamond): the typeclass-based presentation is
  -- specialized to the explicitly supplied map `σ` only inside this construction.
  letI : Algebra R S := algebra σ
  letI : Module R M := sourceModule σ M
  letI : IsScalarTower R S M := IsScalarTower.of_compHom R S M
  ModuleCat.ofHom (PrincipalParts.universalDifferential (R := R) (S := S) (M := M) k)

/-- Order-`k` differential operators between bundled `S`-modules, relative to the explicit map
`σ : R →+* S`. -/
abbrev operators (σ : R →+* S) (M : ModuleCat.{u} S) (k : ℕ)
    (N : ModuleCat.{u} S) :=
  ModuleCat.DifferentialOperators.ofOrder σ M k N

namespace functor

end functor

end PrincipalParts.RingHom

end
