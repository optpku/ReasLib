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
import ReasLib.Tactic.StacksAttribute

/-!
# Principal parts attached to an explicit ring homomorphism

The presentation-level principal-parts API is expressed using typeclass-supplied algebra and
module structures.  This file gives its reusable categorical interface: the ring map is an
explicit argument and modules are bundled in `ModuleCat`. The algebra, restricted module and
scalar tower are selected locally using the supplied homomorphism.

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

add_to_stacks 09CL "ring-hom algebra support" RingHom.toAlgebra

add_to_stacks 09CL "ring-hom module support" Module.compHom

/-- The `k`-th principal-parts module attached to an explicit ring homomorphism `σ : R →+* S`. -/
@[stacks 09CL "explicit ring-hom module"]
abbrev module (σ : R →+* S) (M : ModuleCat.{u} S) (k : ℕ) : ModuleCat.{u} S :=
  -- Local instance justification (instance diamond): `σ` determines this algebra and its
  -- restricted module action, while another map with the same endpoints need not agree.
  letI : Algebra R S := σ.toAlgebra
  letI : Module R M := Module.compHom M σ
  letI : IsScalarTower R S M := IsScalarTower.of_compHom R S M
  ModuleCat.of S (PrincipalParts.module R S M k)

/-- The universal class of an element in principal parts attached to an explicit ring map. -/
abbrev universalClass (σ : R →+* S) (M : ModuleCat.{u} S) (k : ℕ) (m : M) :
    module σ M k :=
  -- Local instance justification (instance diamond): the explicit map `σ` is the unique scalar
  -- choice for this adapter call, but it is not coherent across all maps `R →+* S`.
  letI : Algebra R S := σ.toAlgebra
  letI : Module R M := Module.compHom M σ
  letI : IsScalarTower R S M := IsScalarTower.of_compHom R S M
  PrincipalParts.universalDifferential (R := R) (S := S) (M := M) k m

/-- The universal differential as a morphism after restricting scalars along the explicit ring
map. -/
noncomputable def universalDifferential (σ : R →+* S) (M : ModuleCat.{u} S) (k : ℕ) :
    (ModuleCat.restrictScalars σ).obj M ⟶
      (ModuleCat.restrictScalars σ).obj (module σ M k) :=
  -- Local instance justification (instance diamond): the typeclass-based presentation is
  -- specialized to the explicitly supplied map `σ` only inside this construction.
  letI : Algebra R S := σ.toAlgebra
  letI : Module R M := Module.compHom M σ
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
