/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.DualObstruction.Existence
import StacksCheckRecall

/-!
# Existence of a naive cotangent obstruction class

In Situation 98.24.2, compatibility of obstruction classes with the connecting
map of a short exact sequence of deformation situations produces a class
`ξ ∈ H¹(K ⊗^L NL{A⁄Λ})` recovering every `o_x(A')` and matching the canonical
element of Remark 98.21.8.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open AlgebraicGeometry.GroupoidsOver
open scoped NaiveCotangent

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {X : GroupoidsOver S} 

namespace DualObstruction

/- Lemma 98.24.3. In Situation 98.24.2, assume furthermore that given a short
exact sequence of deformation situations as in Remark 98.21.5 and a lift
`x₂'` of `x` to `A₂'`, the obstruction `o_x(A₃')` equals `∂ θ`, where `θ` is
the class in `H¹(K ⊗^L I₁)` of the restriction `x₂'|Spec(A₁')` via
`A₁' ≃ A[I₁]` and `T_x ≅ H¹(K ⊗^L -)`. Then there exists
`ξ ∈ H¹(K ⊗^L NL{A⁄Λ})` such that `ξ_{A'} = o_x(A')` for every deformation
situation `(x, A' → A)`, and `ξ_can` matches the canonical element of
Remark 98.21.8 via `T_x ≅ H¹(K ⊗^L -)`. -/

end DualObstruction

end AlgebraicGeometry.GroupoidsOver
