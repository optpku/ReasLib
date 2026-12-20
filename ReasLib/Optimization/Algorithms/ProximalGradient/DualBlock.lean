/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.Dual
public import ReasLib.Algebra.Group.BlockUpdate

/-!
# Primal representation of dual block proximal gradient

A primal point maximizes the pairing with the sum of the current dual blocks minus the
primal objective term. A proximal update then changes only the selected dual block, using
the reciprocal of the strong convexity parameter. A trajectory records this argmax and
one-block update at every iteration, and the cyclic selector takes the iteration index
modulo the positive block count.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

universe u

section

variable {ι : Type*}
variable {E : Type u}
variable [NormedAddCommGroup E] [Module ℝ E]

/-- The set of full block-vector updates obtained by applying the canonical primal proximal
`y`-step to block `i` and reinserting its displacement into the current block vector. -/
def dual_block_proximal_gradient_primal_y_step
    (g : ι → E → EReal) (σ : PosReal) (x : E) (y : ι → E) (i : ι) :
    Set (ι → E) :=
  (fun yiNext ↦ block_coordinate_update y i (yiNext - y i)) ''
    dual_proximal_gradient_primal_y_step (g i) LinearMap.id x (y i) σ⁻¹

/-- Membership in the block update set is equivalent to choosing an updated active block from the
canonical one-block primal owner and reinserting it into the full block vector. -/
theorem mem_dual_block_proximal_gradient_primal_y_step_iff
    {g : ι → E → EReal} {σ : PosReal} {x : E} {y yNext : ι → E} {i : ι} :
    yNext ∈ dual_block_proximal_gradient_primal_y_step g σ x y i ↔
      ∃ yiNext ∈ dual_proximal_gradient_primal_y_step (g i) LinearMap.id x (y i) σ⁻¹,
        block_coordinate_update y i (yiNext - y i) = yNext := by
  rfl

end

section

variable {ι : Type*} [Fintype ι]
variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A primal-representation trajectory consists of an initialization and, at every iteration, an
aggregated primal argmax together with the selected-block proximal update. -/
class is_dual_block_proximal_gradient_primal_trajectory
    (f : E → EReal) (g : ι → E → EReal) (σ : PosReal) (block : ℕ → ι)
    (y0 : ι → E) (x : ℕ → E) (y : ℕ → ι → E) : Prop where
  /-- The trajectory starts from the prescribed initialization `y 0 = y0`. -/
  zero : y 0 = y0
  /-- Each iteration satisfies the aggregated argmax condition and selected-block update law. -/
  step :
    ∀ k : ℕ,
      x k ∈ dual_proximal_gradient_primal_x_argmax f LinearMap.id (∑ j, y k j) ∧
        y (k + 1) ∈ dual_block_proximal_gradient_primal_y_step g σ (x k) (y k) (block k)

/-- Coerce a trajectory witness to its per-iteration argmax and update law. -/
instance is_dual_block_proximal_gradient_primal_trajectory.instCoeFun
    (f : E → EReal) (g : ι → E → EReal) (σ : PosReal) (block : ℕ → ι)
    (y0 : ι → E) (x : ℕ → E) (y : ℕ → ι → E) :
    CoeFun
      (is_dual_block_proximal_gradient_primal_trajectory f g σ block y0 x y)
      (fun _ ↦
        ∀ k : ℕ,
          x k ∈ dual_proximal_gradient_primal_x_argmax f LinearMap.id (∑ j, y k j) ∧
            y (k + 1) ∈ dual_block_proximal_gradient_primal_y_step g σ (x k) (y k) (block k))
    where
  coe h := h.step

/-- A primal-representation trajectory starts from its prescribed initialization. -/
theorem is_dual_block_proximal_gradient_primal_trajectory_zero
    {f : E → EReal} {g : ι → E → EReal} {σ : PosReal} {block : ℕ → ι}
    {y0 : ι → E} {x : ℕ → E} {y : ℕ → ι → E}
    (h : is_dual_block_proximal_gradient_primal_trajectory f g σ block y0 x y) :
    y 0 = y0 :=
  h.1

/-- At iteration `k`, a trajectory satisfies its aggregated argmax and selected-block update laws. -/
theorem is_dual_block_proximal_gradient_primal_trajectory_step
    {f : E → EReal} {g : ι → E → EReal} {σ : PosReal} {block : ℕ → ι}
    {y0 : ι → E} {x : ℕ → E} {y : ℕ → ι → E}
    (h : is_dual_block_proximal_gradient_primal_trajectory f g σ block y0 x y) (k : ℕ) :
    x k ∈ dual_proximal_gradient_primal_x_argmax f LinearMap.id (∑ j, y k j) ∧
      y (k + 1) ∈ dual_block_proximal_gradient_primal_y_step g σ (x k) (y k) (block k) :=
  h.2 k

end

section

/-- The cyclic block selector into `Fin p`, represented by the remainder of `k` modulo `p`. -/
def dual_block_proximal_gradient_cyclic_block_index (p : ℕ) [NeZero p] (k : ℕ) : Fin p :=
  ⟨k % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩

/-- The cyclic block selector evaluates to the remainder of `k` modulo `p`. -/
theorem dual_block_proximal_gradient_cyclic_block_index_val
    (p : ℕ) [NeZero p] (k : ℕ) :
    (dual_block_proximal_gradient_cyclic_block_index p k : ℕ) = k % p :=
  rfl

end
