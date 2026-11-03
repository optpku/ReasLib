/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Acyclic

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology

/- Lemma 20.37.10 (0BKT): let `(X, 𝒪_X)` be a ringed space, let `K ∈ D(𝒪_X)`, and let `ℬ`
be a basis of opens of `X`. If `H^p(U, H^q(K)) = 0` for every `U ∈ ℬ`, every `q : ℤ`, and
every `p > 0`, then for every `U ∈ ℬ` and every `q : ℤ`, the hypercohomology group `H^q(U, K)`
is canonically isomorphic to `H^0(U, H^q(K))`. -/

end
