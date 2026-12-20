/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.GradedAlgebra.Veronese.Internal
public import ReasLib.Algebra.Group.Action.NatInt
public import Mathlib.Algebra.Module.GradedModule

/-!
# Veronese modules

Selected homogeneous pieces form a direct sum with the restricted Veronese-ring action and
its coordinate-supported internal grading.
-/

@[expose] public section

open scoped DirectSum

universe u

namespace GradedModule

variable {A σ M τ : Type u}
variable [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable [AddCommGroup M] [Module A M] [SetLike τ M] [AddSubgroupClass τ M]
variable (ℳ : ℤ → τ) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]

/-- The `d`th Veronese module is the direct sum of the pieces whose degrees are multiples of
`d`. -/
abbrev Veronese (d : ℕ) :=
  ⨁ n : ℤ, ℳ (n * (d : ℤ))

namespace Veronese

/-- The degree calculation for the action of a Veronese ring piece on a Veronese module piece. -/
theorem smulDegree (d i : ℕ) (j : ℤ) :
    i * d +ᵥ j * (d : ℤ) = (i +ᵥ j) * (d : ℤ) := by
  change ((i * d : ℕ) : ℤ) + j * (d : ℤ) = ((i : ℤ) + j) * (d : ℤ)
  rw [Nat.cast_mul, add_mul]

/-- Homogeneous scalar multiplication restricts to the pieces selected by the Veronese
indices, with its target degree transported by the multiplication identity. -/
def smul (d : ℕ) {i : ℕ} {j : ℤ}
    (x : GradedRing.Veronese.degree 𝒜 d i) (y : ℳ (j * (d : ℤ))) :
    ℳ ((i +ᵥ j) * (d : ℤ)) :=
  Eq.mp (congrArg (fun n : ℤ ↦ (ℳ n : Type u)) (smulDegree d i j))
    (⟨(x : A) • (y : M), SetLike.GradedSMul.smul_mem x.2 y.2⟩ :
      ℳ (i * d +ᵥ j * (d : ℤ)))

/-- The internal degree-`n` subgroup of a Veronese module. -/
def grading (d : ℕ) (n : ℤ) : Submodule ℤ (GradedModule.Veronese ℳ d) where
  carrier := {x | ∀ m, m ≠ n → x m = 0}
  zero_mem' := by intro m hm; rfl
  add_mem' := by
    intro x y hx hy m hm
    simp only [DirectSum.add_apply, hx m hm, hy m hm, add_zero]
  smul_mem' := by
    intro c x hx m hm
    change c • x m = 0
    rw [hx m hm, smul_zero]

end Veronese

end GradedModule
