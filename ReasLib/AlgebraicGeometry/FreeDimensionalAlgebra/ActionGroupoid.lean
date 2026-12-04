/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Algebra.FreeDimensional.Action
public import ReasLib.AlgebraicGeometry.FreeDimensionalAlgebra
public import ReasLib.AlgebraicGeometry.Scheme.UniversalFiniteFree.Points
public import Mathlib.CategoryTheory.NatIso

/-!
# Scheme points and the action groupoid of free algebras

For a scheme `T` and positive rank `d`, a `T`-point of the universal finite free
algebra scheme specifies a free algebra structure over the global sections of `T`.
The equivalence `AlgebraicGeometry.FA.pointArrowEquiv` pairs such a point with a
change of basis in `glFixOne` to describe an arrow in the action groupoid. Its
inverse recovers the group element as the first coordinate.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open CategoryTheory Opposite AlgebraicGeometry
open scoped AlgebraicGeometry
noncomputable section
universe u

namespace AlgebraicGeometry
namespace FA

/-- The scheme-point total arrow equivalence. -/
def pointArrowEquiv (d : ℕ) [NeZero d] (T : Scheme) :
    glFixOne Γ(T, ⊤) d ×
        (T ⟶ UniversalFiniteFreeAlgebra.baseScheme ⟨d, Nat.pos_of_neZero d⟩) ≃
      (Σ m : FreeDimAlgebra Γ(T, ⊤) d, Σ m' : FreeDimAlgebra Γ(T, ⊤) d, m ⟶ m') :=
  (Equiv.prodCongr (Equiv.refl _)
      (UniversalFiniteFreeAlgebra.schemeHomEquiv T ⟨d, Nat.pos_of_neZero d⟩)).trans
    (arrowEquiv Γ(T, ⊤) d)

/-- The first coordinate of a scheme-point arrow is its group label. -/
theorem pointArrowEquiv_fst (d : ℕ) [NeZero d] (T : Scheme)
    (g : glFixOne Γ(T, ⊤) d)
    (f : T ⟶ UniversalFiniteFreeAlgebra.baseScheme ⟨d, Nat.pos_of_neZero d⟩) :
    ((pointArrowEquiv d T).symm
        (arrowEquiv Γ(T, ⊤) d (g, UniversalFiniteFreeAlgebra.schemeHomEquiv T
          ⟨d, Nat.pos_of_neZero d⟩ f))).1 = g := by
  change ((arrowEquiv Γ(T, ⊤) d).symm
    (arrowEquiv Γ(T, ⊤) d (g, UniversalFiniteFreeAlgebra.schemeHomEquiv T
      ⟨d, Nat.pos_of_neZero d⟩ f))).1 = g
  rw [Equiv.symm_apply_apply]

end FA
end AlgebraicGeometry
