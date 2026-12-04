/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.CentralSimple.BrauerGroup.Degree

/-!
# Central simple algebras of fixed degree

For a field `K` and a natural number `d`, `CSA.DegreeAlgebra` is the subtype of
finite-dimensional central simple `K`-algebras of degree `d`. These algebras
have dimension `d ^ 2` over `K`. `CSA.DegreeAlgebra.Isomorphic` expresses the
existence of a `K`-algebra equivalence between two members of this subtype.
-/

@[expose] public section

universe u v

namespace CSA

variable {K : Type u} [Field K]

/-- The subtype of finite central simple `K`-algebras having prescribed degree `d`. -/
def DegreeAlgebra (d : ℕ) : Type (max u (v + 1)) :=
  {A : CSA.{u, v} K // A.degree = d}

/-- Two degree-`d` central simple algebras are isomorphic when they are `K`-algebra equivalent. -/
def DegreeAlgebra.Isomorphic {d : ℕ}
    (A B : DegreeAlgebra.{u, v} (K := K) d) : Prop :=
  Nonempty (A.1 ≃ₐ[K] B.1)

end CSA

end
