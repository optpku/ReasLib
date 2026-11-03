/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Elements
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.Prorepresentable
public import ReasLib.AlgebraicGeometry.FormalDeformation.RestrictedHom.Inverse
public import ReasLib.AlgebraicGeometry.FormalDeformation.TypesCompletion

/-!
# Changing-base 2-cell of explicit restricted Yoneda maps

A morphism `a : ξ ⟶ η` of formal objects, with base map `f = a.base`, induces a
based functor `underline S |_{C_Λ} ⥤ᵇ underline R |_{C_Λ}` by restricted coyoneda
precomposition, and a based 2-cell `underline ξ ∘ f ⟶ underline η` whose component
at `α : S ⟶ A` is the unique cofibered comparison `β_{m,*} ξ_m ⟶ α_{m,*} η_m`
over `id A`. Truncation index `n` denotes the quotient by the maximal-ideal power
`n + 1`, so the least vanishing positive exponent corresponds to the Lean stage
`nilpotencyIndex A`.
-/

@[expose] public section

open CategoryTheory IsLocalRing Opposite ArtinianLocalAlgCat CompleteLocalAlgCat
open scoped BasedFunctor

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CompleteLocalAlgCat

noncomputable section

end

end CompleteLocalAlgCat

variable {F : Type v} [Category.{v} F]

namespace FormalObject

noncomputable section

end

end FormalObject
