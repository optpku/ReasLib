/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Picard
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.TwistCohomology
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace AlgebraicGeometry.ProjectiveSpace

variable (k : Type u) [Field k]

/- Remark 111.52.2 (1): let `k` be a field and write `P^2_k` for
`scheme k 2 = Proj (grading k 2)`, i.e. `Proj(k[X_0, X_1, X_2])`. Every invertible
sheaf on `P^2_k` is isomorphic to `𝒪(n) = twistingSheaf k 2 n` for some `n : ℤ`. -/

/- Remark 111.52.2 (2): global sections of `𝒪(n)` on `P^2_k` recover the degree-`n`
part of `k[X_0, X_1, X_2]`, including negative degrees. -/

/- Remark 111.52.2 (3): for a quasi-coherent sheaf `F` on `P^2_k`, the twist
`F(n)` is definitionally tensoring `F` with the canonical twisting sheaf
`twistingSheaf k 2 n`. -/

end AlgebraicGeometry.ProjectiveSpace
