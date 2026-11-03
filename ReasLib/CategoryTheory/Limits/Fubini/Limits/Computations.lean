/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.Fubini.Limits.Comparison

/-!
# Computations for limit Fubini totalization and comparisons

This leaf records the vertex, cone-leg, morphism, and comparison-component formulas needed by
downstream calculations without requiring definitions to be unfolded.
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Limits

open CategoryTheory Functor

variable {I : Type u₁} [Category.{v₁} I]
variable {J : Type u₂} [Category.{v₂} J]
variable {C : Type u₃} [Category.{v₃} C]

namespace DiagramOfCones

variable {M : I × J ⥤ C} (D : DiagramOfCones (curry.obj M))

/- Proof strategy: unfold `curryTotalFunctor`; both totalization and `Cone.postcompose`
preserve the cone vertex. -/

/- Proof strategy: unfold `curryTotalFunctor`; compute the totalization component and then
the component of `Cone.postcompose` along `currying.symm.unitIso`. -/

/- Proof strategy: unfold `curryTotalFunctor` and functor composition; use
`totalConeFunctor_map_hom`, then the fact that `Cone.postcompose` retains the cone-morphism
hom field. -/

section Comparisons

variable (M : I × J ⥤ C)

end Comparisons

end DiagramOfCones

end CategoryTheory.Limits
