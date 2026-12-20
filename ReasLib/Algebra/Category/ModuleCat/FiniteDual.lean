/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Module.ULift
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import ReasLib.Algebra.Category.ModuleCat.Topology.Limit
public import ReasLib.CategoryTheory.InverseSystem.Positive

/-!
# The finite topology on the algebraic dual

For a vector space `V` over a field `k`, `FiniteDual.topology` is the coarsest
topology on the algebraic dual of `V` making restriction to the dual of each
finite-dimensional subspace continuous, with each target dual given the
discrete topology. A basic neighborhood of a functional consists of the
functionals agreeing with it on a fixed finite-dimensional subspace.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u v

namespace FiniteDual

/-- The finite topology on the algebraic dual of a vector space: restriction to every
finite-dimensional subspace is continuous when the target dual is discrete. -/
@[implicit_reducible]
def topology (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] :
    TopologicalSpace (Module.Dual k V) :=
  ⨅ W : {W : Submodule k V // FiniteDimensional k W},
    TopologicalSpace.induced W.1.dualRestrict ⊥

end FiniteDual
