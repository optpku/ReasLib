/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Optimality

/-!
# Gradient orthogonality in affine searches

At a differentiable minimum on an affine subspace the gradient is
orthogonal to its direction. If every earlier gradient belongs to the
direction of each later search space, exact minimization on those spaces
therefore gives pairwise orthogonal gradients. This applies in particular
to the affine spaces through the initial iterate directed by the spans
of the preceding gradients.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*
  (2018), Chapter 1.
-/

open scoped Gradient

public section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Suppose `f` is differentiable at every iterate and each positive iterate `x k` lies in
and minimizes `f` on its affine search space `searchSpace k`. If every earlier gradient lies
in the direction of every later search space, then gradients at distinct iterates are
orthogonal. -/
-- For `a < b`, apply first-order optimality at stage `b` to the direction `∇ f (x a)`.
-- Symmetry of the real inner product gives the identity in the opposite order.
theorem AffineSearch.gradients_pairwise_orthogonal
    (f : E → ℝ) (x : ℕ → E) (searchSpace : ℕ → AffineSubspace ℝ E)
    (hdiff : ∀ k : ℕ, DifferentiableAt ℝ f (x k))
    (hdir : ∀ {a b : ℕ}, a < b → ∇ f (x a) ∈ (searchSpace b).direction)
    (hmin : ∀ k : ℕ, 0 < k →
      x k ∈ searchSpace k ∧ IsMinOn f (searchSpace k : Set E) (x k))
    {k i : ℕ} (hki : k ≠ i) :
    inner ℝ (∇ f (x k)) (∇ f (x i)) = 0 := by
  have hlt : ∀ {a b : ℕ}, a < b → inner ℝ (∇ f (x b)) (∇ f (x a)) = 0 := by
    intro a b hab
    have hbmin := hmin b (Nat.zero_lt_of_lt hab)
    exact
      IsMinOn.inner_gradient_eq_zero_of_mem_affine_direction
        (hdiff b) hbmin.1 hbmin.2 (hdir hab)
  rcases lt_or_gt_of_ne hki with hki | hki
  · rw [real_inner_comm (∇ f (x i)) (∇ f (x k))]
    exact hlt hki
  · exact hlt hki

/-- Suppose `f` is differentiable at every iterate and each positive iterate `x k` lies in
and minimizes `f` on the affine subspace through `x 0` directed by the span of the gradients
at indices less than `k`. Then the gradients at distinct iterates are orthogonal. -/
-- Each earlier gradient belongs to the span that defines the later search direction.
theorem gradients_pairwise_orthogonal_of_isMinOn_affineSpan_gradients
    (f : E → ℝ) (x : ℕ → E)
    (hdiff : ∀ k : ℕ, DifferentiableAt ℝ f (x k))
    (hmin : ∀ k : ℕ, 0 < k →
      let searchSpace : AffineSubspace ℝ E :=
        AffineSubspace.mk' (x 0)
          (Submodule.span ℝ (Set.range fun j : Fin k ↦ ∇ f (x j)))
      x k ∈ searchSpace ∧ IsMinOn f (searchSpace : Set E) (x k))
    {k i : ℕ} (hki : k ≠ i) :
    inner ℝ (∇ f (x k)) (∇ f (x i)) = 0 := by
  let searchSpace : ℕ → AffineSubspace ℝ E := fun k ↦
      AffineSubspace.mk' (x 0)
        (Submodule.span ℝ (Set.range fun j : Fin k ↦ ∇ f (x j)))
  have hdir : ∀ {a b : ℕ}, a < b → ∇ f (x a) ∈ (searchSpace b).direction := by
    intro a b hab
    change ∇ f (x a) ∈
      (AffineSubspace.mk' (x 0)
        (Submodule.span ℝ (Set.range fun j : Fin b ↦ ∇ f (x j)))).direction
    rw [AffineSubspace.direction_mk']
    exact Submodule.subset_span ⟨⟨a, hab⟩, rfl⟩
  have hmin' : ∀ k : ℕ, 0 < k →
      x k ∈ searchSpace k ∧ IsMinOn f (searchSpace k : Set E) (x k) := by
    intro k hk
    exact hmin k hk
  exact
    AffineSearch.gradients_pairwise_orthogonal
      f x searchSpace hdiff hdir hmin' hki

end
