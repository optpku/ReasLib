/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Algebra.Map

/-!
# Affine formulas for maps of conormal algebras

The canonical map of conormal algebras associated to a commutative square is characterized
degreewise on compatible affine charts by the induced map of associated graded rings.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ConormalAlgebra

variable {Z X Z' X' : Scheme.{u}}
variable {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}

/-- The inverse image of a compatible ambient affine open contains the inverse image along the
upper horizontal morphism of the corresponding immersed affine open. -/
theorem affinePreimage_le (sq : CommSq f i i' g)
    (U : X.affineOpens) (U' : X'.affineOpens)
    (e : (U : X.Opens) ≤ g ⁻¹ᵁ (U' : X'.Opens)) :
    i ⁻¹ᵁ (U : X.Opens) ≤ f ⁻¹ᵁ (i' ⁻¹ᵁ (U' : X'.Opens)) := by
  intro z hz
  change (f ≫ i').base z ∈ (U' : X'.Opens)
  rw [sq.w]
  exact e hz

end AlgebraicGeometry.Scheme.ConormalAlgebra
