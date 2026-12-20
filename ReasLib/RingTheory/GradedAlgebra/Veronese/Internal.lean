/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.GradedAlgebra.Veronese.Basic

/-!
# Homogeneous submodules of a Veronese ring

The `d`-Veronese ring places the original degree `n * d` piece in degree `n`.
`GradedRing.Veronese.grading` realizes this piece inside the Veronese direct sum
as the `ℤ`-submodule of elements whose components vanish in every degree other than `n`.
-/

@[expose] public section

open scoped DirectSum

universe u

namespace GradedRing.Veronese

variable {A σ : Type u}
variable [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The degree-`n` summand in the Veronese direct-sum ring. -/
def grading (d n : ℕ) : Submodule ℤ (GradedRing.Veronese 𝒜 d) where
  carrier := {x | ∀ m, m ≠ n → x m = 0}
  zero_mem' := by intro m hm; rfl
  add_mem' := by
    intro x y hx hy m hm
    simp only [DirectSum.add_apply, hx m hm, hy m hm, add_zero]
  smul_mem' := by
    intro c x hx m hm
    change c • x m = 0
    rw [hx m hm, smul_zero]

end GradedRing.Veronese
