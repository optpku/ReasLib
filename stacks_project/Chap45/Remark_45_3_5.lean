/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Correspondence.Transpose.Graph

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k]
variable (X Y : SchemeOverField k)
variable [Smooth X.hom]  [EquidimensionalSpace X.left]
variable [Smooth Y.hom]  [EquidimensionalSpace Y.left]
variable (d e : ℕ)
variable (hXdim : topologicalKrullDim X.left = (d : WithBot ℕ∞))
variable (hYdim : topologicalKrullDim Y.left = (e : WithBot ℕ∞))
variable (r n : ℤ)

variable (f : Y ⟶ X)

/- Remark 45.3.5 (1): switching the factors gives the transpose equivalence
`Corr^r(X, Y) ≃ₗ[ℚ] Corr^(d - e + r)(Y, X)`. -/

/- Cycle-level companion: factor exchange acts on algebraic cycles. -/

/- Chow-class companion: factor exchange descends from cycles to their Chow classes. -/

/- Graph companion: the transpose of `[Γ_f]` is the class `[Γ_fᵗ]`. -/

end AlgebraicGeometry
