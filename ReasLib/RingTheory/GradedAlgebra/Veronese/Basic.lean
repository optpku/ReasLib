/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Veronese rings

The `d`-Veronese ring of a nonnegatively graded commutative ring is the direct sum of the
homogeneous pieces whose degrees are multiples of `d`.
-/

@[expose] public section

open scoped DirectSum

noncomputable section

universe u

namespace GradedRing.Veronese

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The degree-`n` homogeneous piece of the `d`-Veronese ring. -/
abbrev degree (d n : ℕ) : Type u :=
  𝒜 (n * d)

end GradedRing.Veronese

namespace GradedRing

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]

/-- The `d`-Veronese ring of a nonnegatively graded commutative ring. -/
abbrev Veronese (𝒜 : ℕ → σ) [GradedRing 𝒜] (d : ℕ) : Type u :=
  ⨁ n : ℕ, Veronese.degree 𝒜 d n

namespace Veronese

variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The unit in degree zero of the `d`-Veronese grading. -/
abbrev one (d : ℕ) : degree 𝒜 d 0 :=
  Eq.mp (congrArg (fun i : ℕ ↦ (𝒜 i : Type u)) (Nat.zero_mul d).symm) (1 : 𝒜 0)

/-- Multiplication of two homogeneous pieces of the `d`-Veronese grading. -/
abbrev mul (d m n : ℕ) :
    degree 𝒜 d m → degree 𝒜 d n → degree 𝒜 d (m + n) :=
  fun x y ↦
    Eq.mp (congrArg (fun i : ℕ ↦ (𝒜 i : Type u)) (Nat.add_mul m n d).symm) <|
      (⟨(x : A) * (y : A), SetLike.mul_mem_graded x.prop y.prop⟩ : 𝒜 (m * d + n * d))

/-- The Veronese unit supplies the canonical graded unit. -/
noncomputable instance instGOne (d : ℕ) :
    GradedMonoid.GOne (degree 𝒜 d) where
  one := one 𝒜 d

end Veronese

end GradedRing
