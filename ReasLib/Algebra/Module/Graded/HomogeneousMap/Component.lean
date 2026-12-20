/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Module.Graded.HomogeneousMap
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Tactic.CrossRefAttribute

/-!
# Component maps of homogeneous maps

This leaf exposes the data-level operations needed by graded-map consumers.  A homogeneous map can
be restricted to one source component, scalar multiplication by a homogeneous element can be
packaged as a homogeneous endomorphism, and an endomorphism can be iterated together with its
degree function.  The constructions are independent of polynomial rings, quotient gradings, and
Noetherian hypotheses.

The component map is kept separate from projection theorems: it is a concrete linear map, while
membership, computation, and power-compatibility laws are Prop-valued companions.  This lets
downstream code build kernels, ranges, and rank-nullity statements from one shared data owner.
-/

@[expose] public section

universe i j w u v x y p

namespace GradedModule.MapsTo

variable {ι : Type i} {κ : Type j}
variable {R : Type u} [Semiring R]
variable {M : Type x} [AddCommMonoid M] [Module R M]
variable {N : Type y} [AddCommMonoid N] [Module R N]
variable {S : Type v} [Semiring S]
variable [Module S M] [Module S N] [SMulCommClass S R N]

/-- Stacks `09MN`: restrict a homogeneous map to one source component and its degree-selected target
component.

The scalar-change compatibility is required only here, where the map is viewed as `R`-linear;
the root `MapsTo` predicate itself remains independent of this extra bridge. -/
@[stacks 09MN "homogeneous map component linear map"]
def componentMap
    {source : ι → Submodule R M} {target : κ → Submodule R N}
    {degree : ι → κ} (f : GradedModule.MapsTo S source target degree)
    [LinearMap.CompatibleSMul M N R S] (i : ι) :
    source i →ₗ[R] target (degree i) :=
  LinearMap.codRestrict (target (degree i))
    ((LinearMap.restrictScalars R (GradedModule.MapsTo.toLinearMap f)).domRestrict (source i))
    (fun x ↦ map_mem f x.2)

/-- Stacks `09MN`: reindex a component map along an equality of grading indices. -/
@[stacks 09MN "homogeneous map component index transport"]
def componentMapOfEq
    {source : ι → Submodule R M} {target : κ → Submodule R N}
    {degree : ι → κ} (f : GradedModule.MapsTo S source target degree)
    [LinearMap.CompatibleSMul M N R S] (i : ι) {j : κ} (h : degree i = j) :
    source i →ₗ[R] target j :=
  h ▸ componentMap f i

section Composition

variable {ν : Type w} {P : Type p} [AddCommMonoid P] [Module R P]
variable [Module S P] [SMulCommClass S R P]

end Composition

section Iterate

variable [SMulCommClass S R M]

/-- Stacks `09MN`: iterate a homogeneous endomorphism together with its degree function. -/
@[stacks 09MN "iterated homogeneous map"]
def pow
    {source : ι → Submodule R M} {degree : ι → ι}
    (f : GradedModule.MapsTo S source source degree) :
    (r : ℕ) → GradedModule.MapsTo S source source (degree^[r])
  | 0 => GradedModule.MapsTo.id (S := S) source
  | r + 1 => GradedModule.MapsTo.comp (pow f r) f

end Iterate

end GradedModule.MapsTo

namespace GradedModule.MapsTo

universe a b r s m t z

variable {ιA : Type a} {ιM : Type b} [VAdd ιA ιM]
variable {R : Type r} [Semiring R]
variable {A : Type s}
variable {σ : Type z} [SetLike σ A]
variable {M : Type m} [AddCommMonoid M] [Module R M]
variable {T : Type t} [Semiring T] [Module T M]
variable [DistribSMul A M] [SMulCommClass A T M] [SMulCommClass T R M]

end GradedModule.MapsTo
