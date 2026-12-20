/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.UniformSpace.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs

/-!
# Linear topology on a tensor product

For linearly topologized modules `M` and `N` over a commutative ring `R`, the algebraic
tensor product `M ⊗[R] N` carries the linear topology whose fundamental open submodules are the
images of `U ⊗ N + M ⊗ V` as `U` and `V` run through open submodules. The topology on `R` is
immaterial for this construction.
-/

@[expose] public section

noncomputable section

open Filter TensorProduct
open scoped Topology

universe u

namespace TensorProduct

variable (R M N : Type u)
variable [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The image of `U ⊗ N + M ⊗ V` in `M ⊗[R] N`, as an `R`-submodule. -/
def fundamentalSubmodule (U : Submodule R M) (V : Submodule R N) :
    Submodule R (M ⊗[R] N) :=
  LinearMap.range (map U.subtype LinearMap.id) ⊔ LinearMap.range (map LinearMap.id V.subtype)

variable [TopologicalSpace M] [TopologicalSpace N]
variable [IsLinearTopology R M] [IsLinearTopology R N]

/-- The linear topology on `M ⊗[R] N` induced by the discrete topologies on the stage tensors
`(M ⧸ U) ⊗[R] (N ⧸ V)` as `U ⊆ M` and `V ⊆ N` run through open submodules. -/
@[implicit_reducible]
def linearTopology : TopologicalSpace (M ⊗[R] N) :=
  ⨅ (U : Submodule R M) (V : Submodule R N) (_ : IsOpen (U : Set M))
    (_ : IsOpen (V : Set N)),
    TopologicalSpace.induced (map U.mkQ V.mkQ)
      (⊥ : TopologicalSpace ((M ⧸ U) ⊗[R] (N ⧸ V)))

/-- The usual tensor product `M ⊗[R] N`, as a type synonym to carry the linear tensor topology
without registering a global topology on `TensorProduct`. -/
def Linear : Type u := M ⊗[R] N

namespace Linear

/-- The linearly topologized tensor product inherits the algebraic additive group structure. -/
instance instAddCommGroup : AddCommGroup (Linear R M N) :=
  inferInstanceAs (AddCommGroup (M ⊗[R] N))

/-- The linearly topologized tensor product inherits the algebraic `R`-module structure. -/
instance instModule : Module R (Linear R M N) :=
  inferInstanceAs (Module R (M ⊗[R] N))

/-- The linear topology on the tensor product of linearly topologized modules. -/
instance instTopologicalSpace : TopologicalSpace (Linear R M N) := linearTopology R M N

variable [IsTopologicalAddGroup M] [IsTopologicalAddGroup N]

/-- The underlying algebraic identification of the linearly topologized tensor product. -/
def equiv : Linear R M N ≃ₗ[R] M ⊗[R] N := LinearEquiv.refl R (M ⊗[R] N)

end Linear

end TensorProduct
