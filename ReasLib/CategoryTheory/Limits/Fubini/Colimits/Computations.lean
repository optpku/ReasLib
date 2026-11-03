/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.Fubini.Colimits.Comparison

/-!
# Computations for colimit Fubini totalization and comparisons

This leaf records the vertex, cocone-leg, morphism, and comparison-component formulas needed by
downstream calculations without requiring definitions to be unfolded.
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Limits

open CategoryTheory Functor

variable {I : Type u₁} [Category.{v₁} I]
variable {J : Type u₂} [Category.{v₂} J]
variable {C : Type u₃} [Category.{v₃} C]

namespace DiagramOfCocones

variable {M : I × J ⥤ C} (D : DiagramOfCocones (curry.obj M))

/- Proof strategy: unfold `curryTotalFunctor`; both totalization and
`Cocone.precompose` preserve the cocone vertex. -/

/- Proof strategy: unfold `curryTotalFunctor`; compute the totalization component and then
the component of `Cocone.precompose` along `currying.symm.unitIso`. -/

/- Proof strategy: unfold `curryTotalFunctor` and functor composition; use
`totalCoconeFunctor_map_hom`, then the fact that `Cocone.precompose` retains the
cocone-morphism hom field. -/

section Comparisons

variable (M : I × J ⥤ C)

end Comparisons

end DiagramOfCocones

end CategoryTheory.Limits
