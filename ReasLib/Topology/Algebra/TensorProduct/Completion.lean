/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.UniformSpace.Defs
public import Mathlib.Topology.UniformSpace.CompleteSeparated
public import ReasLib.Topology.Algebra.TensorProduct.LinearTopology

/-!
# Completed tensor product of linearly topologized modules

The completed tensor product of linearly topologized modules `M` and `N` is the inverse limit
of the stage tensors `(M ⧸ U) ⊗[R] (N ⧸ V)` as `U` and `V` run through open submodules. This is
the completion of `TensorProduct.Linear R M N`, equally the inverse limit of the quotients
`(M ⊗[R] N) ⧸ (U ⊗ N + M ⊗ V)`.
-/

@[expose] public section

noncomputable section

open TensorProduct

universe u

namespace TensorProduct

variable (R M N : Type u)
variable [CommRing R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
variable [AddCommGroup N] [Module R N] [TopologicalSpace N]

/-- The completed tensor product, realized as the inverse limit of the stage tensors
`(M ⧸ U) ⊗[R] (N ⧸ V)` over open submodules `U ⊆ M` and `V ⊆ N`. -/
def Completed : Type u :=
  { f : ∀ (U : {U : Submodule R M // IsOpen (U : Set M)})
      (V : {V : Submodule R N // IsOpen (V : Set N)}),
      (M ⧸ U.1) ⊗[R] (N ⧸ V.1) //
    ∀ (U U' : {U : Submodule R M // IsOpen (U : Set M)})
      (V V' : {V : Submodule R N // IsOpen (V : Set N)})
      (hUU' : U.1 ≤ U'.1) (hVV' : V.1 ≤ V'.1),
      map (Submodule.factor hUU') (Submodule.factor hVV') (f U V) = f U' V' }

namespace QuotientLimit

end QuotientLimit

namespace Completed

/-- The inverse-limit topology on the completed tensor product, induced from the product of
discrete topologies on the stage tensors. -/
instance instTopologicalSpace : TopologicalSpace (Completed R M N) :=
  TopologicalSpace.induced Subtype.val <|
    ⨅ (U : {U : Submodule R M // IsOpen (U : Set M)})
      (V : {V : Submodule R N // IsOpen (V : Set N)}),
      TopologicalSpace.induced (fun f ↦ f U V)
        (⊥ : TopologicalSpace ((M ⧸ U.1) ⊗[R] (N ⧸ V.1)))

variable [IsTopologicalAddGroup M] [IsTopologicalAddGroup N]
variable [IsLinearTopology R M] [IsLinearTopology R N]

end Completed

end TensorProduct
