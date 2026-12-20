/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import Mathlib.Algebra.BrauerGroup.Defs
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
  {A : CSA.{u, v} K // Algebra.IsCentralSimple.degree K A = d}

/-- Two degree-`d` central simple algebras are isomorphic when they are `K`-algebra equivalent. -/
def DegreeAlgebra.Isomorphic {d : ℕ}
    (A B : DegreeAlgebra.{u, v} (K := K) d) : Prop :=
  Nonempty (A.1 ≃ₐ[K] B.1)

end CSA

end
