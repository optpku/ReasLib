/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.RefinedGysin.TrivialRestriction

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
   [IsQuasiSeparated B]
variable (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
variable (δ : Points B → ℤ) 
variable (k : ℤ)

/- Remark 82.22.2: Let `S`, `B`, `X`, `L`, `s` and `i : D ⟶ X` be as in
Definition 82.22.1, and assume that the pullback of `L` to `D = Z(s)` is
isomorphic to `𝒪_D`. Then there is a canonical additive map
`i* : Z_{k+1}(X) ⟶ Z_k(D)` on cycles, determined by `i*[W] = 0` whenever
`W ⊆ D`. -/

end AlgebraicGeometry.AlgebraicSpace
