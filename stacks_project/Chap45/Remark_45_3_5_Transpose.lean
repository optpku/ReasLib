/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Correspondence.Transpose.Graph

@[expose] public section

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

/- Compatibility check for factor exchange on raw algebraic cycles. -/

/- Compatibility check for factor exchange on represented Chow classes. -/

/- Compatibility check for transpose of rational correspondences. -/

/- Compatibility check for transpose of a graph correspondence. -/

end AlgebraicGeometry
