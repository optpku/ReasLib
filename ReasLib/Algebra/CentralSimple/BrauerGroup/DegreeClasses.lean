/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.CentralSimple.BrauerGroup.Degree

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
