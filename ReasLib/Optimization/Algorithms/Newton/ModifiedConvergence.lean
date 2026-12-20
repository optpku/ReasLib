/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
public import ReasLib.Optimization.Algorithms.Newton.Modified
public import ReasLib.Optimization.LineSearch.ExactConvergence

/-!
# Gradient convergence for modified Newton iteration

A positive-definite corrected Hessian makes the modified Newton direction
a descent direction at each nonstationary iterate. A uniform lower bound
on normalized descent keeps the directions at a fixed positive angle
margin from orthogonality to the negative gradient. With exact line
search, this implies that the gradients tend to zero when the iterates
lie in an open twice continuously differentiable domain and the relative
initial sublevel set is compact.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming* (2006), Chapter 3
-/

public section

noncomputable section

open Filter
open scoped Gradient Topology

namespace Newton

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- A modified Newton run has uniform descent if a single `κ > 0` bounds the
negative directional derivative per unit direction below by `1 / κ` times
the gradient norm at every nonstationary iterate. -/
@[expose] def ModifiedRun.HasUniformDescent (A : ModifiedRun n f) : Prop :=
  ∃ κ > 0, ∀ k : ℕ, ∇ f (A.x k) ≠ 0 →
    -(inner ℝ (∇ f (A.x k)) (A.d k)) / ‖A.d k‖ ≥ (1 / κ) * ‖∇ f (A.x k)‖

/-- A modified Newton run equipped with a certificate of uniform descent at its
nonstationary iterates. The underlying run supplies the iterates, corrected
Hessians, directions and exact line-search steps. -/
structure ModifiedRunWithUniformDescent (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    extends ModifiedRun n f where
  hasUniformDescent : toModifiedRun.HasUniformDescent

namespace ModifiedRunWithUniformDescent

/-- Pair a modified Newton run with its uniform descent certificate. -/
@[expose] def ofRun (A : ModifiedRun n f) (h : A.HasUniformDescent) :
    ModifiedRunWithUniformDescent n f where
  toModifiedRun := A
  hasUniformDescent := h

/-- The iterate sequence inherited from the underlying modified Newton run. -/
@[expose] def iterates (A : ModifiedRunWithUniformDescent n f) :
    ℕ → EuclideanSpace ℝ (Fin n) :=
  A.toModifiedRun.iterates

/-- Evaluating the iterate sequence at `k` returns the stored iterate `x k`. -/
@[simp] theorem iterates_apply (A : ModifiedRunWithUniformDescent n f) (k : ℕ) :
    A.iterates k = A.x k :=
  rfl

end ModifiedRunWithUniformDescent

namespace ModifiedRun

/-- There is a fixed positive margin below `π / 2` for the angle between each
nonstationary search direction and the corresponding negative gradient. -/
private def HasUniformAngleGap (A : ModifiedRun n f) : Prop :=
  ∃ μ > 0, ∀ k : ℕ, ∇ f (A.x k) ≠ 0 →
    InnerProductGeometry.angle (A.d k) (-(∇ f (A.x k))) ≤ Real.pi / 2 - μ

/-- The corrected Newton direction is nonzero whenever the gradient is nonzero. -/
theorem direction_ne_of_gradient_ne (A : ModifiedRun n f) (k : ℕ)
    (hk : ∇ f (A.x k) ≠ 0) : A.d k ≠ 0 := by
  -- Read the corrected linear system at `d_k = 0` and contradict the nonzero gradient.
  intro hd
  have hsystem : (0 : Fin n → ℝ) = -(∇ f (A.x k)).ofLp := by
    simpa [hd] using A.linearSystem_eq_neg_gradient k
  have hzero : ∇ f (A.x k) = 0 := by
    simpa using hsystem.symm
  exact hk hzero

/-- The positive-definite corrected Hessian makes the modified Newton direction
a descent direction at every nonstationary iterate. -/
theorem isDescentDirectionAt (A : ModifiedRun n f) (k : ℕ)
    (hk : ∇ f (A.x k) ≠ 0) : IsDescentDirectionAt f (A.x k) (A.d k) := by
  -- Rewrite the descent test to the gradient pairing inequality.
  rw [isDescentDirectionAt_iff]
  have hd_ne : A.d k ≠ 0 :=
    A.direction_ne_of_gradient_ne k hk
  have hpos :
      0 < dotProduct (A.d k).ofLp ((A.correctedMatrix k).mulVec (A.d k).ofLp) :=
    Matrix.PosDef.dotProduct_mulVec_pos (A.corrected_posDef k) (by simpa using hd_ne)
  have hrewrite :
      dotProduct (A.d k).ofLp ((A.correctedMatrix k).mulVec (A.d k).ofLp) =
        -inner ℝ (A.g k) (A.d k) := by
    -- Convert the positive-definite quadratic form to the gradient pairing using the
    -- recorded corrected linear system.
    rw [A.linearSystem k, dotProduct_neg]
    have hdot :
        dotProduct (A.d k).ofLp (A.g k).ofLp = inner ℝ (A.g k) (A.d k) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct]
    rw [hdot]
  have hinner_neg_g : inner ℝ (A.g k) (A.d k) < 0 := by
    linarith [hpos, hrewrite]
  simpa [A.gradient_eq k] using hinner_neg_g

/-- With a uniform angle margin and a compact relative initial sublevel set in an
open `C²` domain containing the iterates, the modified Newton gradients tend to zero. -/
private theorem gradient_tendsto_zero_of_angle_gap
    (A : ModifiedRun n f) (D : Set (EuclideanSpace ℝ (Fin n)))
    (hD_open : IsOpen D)
    (h_contDiff : ContDiffOn ℝ 2 f D)
    (h_compact : IsCompact (D ∩ {x | f x ≤ f A.x0}))
    (h_mem : ∀ k, A.x k ∈ D)
    (hgap : A.HasUniformAngleGap) :
    Tendsto (fun k ↦ ∇ f (A.x k)) atTop (𝓝 0) := by
  by_cases hstop : ∃ k : ℕ, ∇ f (A.x k) = 0
  · rcases hstop with ⟨k0, hk0⟩
    have htail_zero : ∀ m : ℕ, ∇ f (A.x (k0 + m)) = 0 := by
      intro m
      induction m with
      | zero =>
          simpa using hk0
      | succ m hm =>
          have hlin :
              (A.correctedMatrix (k0 + m)).mulVec (A.d (k0 + m)).ofLp = 0 := by
            simpa [hm] using A.linearSystem_eq_neg_gradient (k0 + m)
          have hd_zero : A.d (k0 + m) = 0 := by
            by_contra hd_ne
            have hpos :=
              Matrix.PosDef.dotProduct_mulVec_pos (A.corrected_posDef (k0 + m))
                (x := (A.d (k0 + m)).ofLp) (by simpa using hd_ne)
            rw [hlin, dotProduct_zero] at hpos
            linarith
          have hxnext : A.x (k0 + (m + 1)) = A.x (k0 + m) := by
            simpa [Nat.add_assoc, hd_zero] using A.update (k0 + m)
          -- Once one iterate is stationary, the corrected linear system forces a zero step, so
          -- the subsequent iterate coincides with the current one and the gradient stays zero.
          simpa [hxnext] using hm
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨k0, ?_⟩
    intro n hn
    rcases Nat.exists_eq_add_of_le hn with ⟨m, rfl⟩
    simpa [htail_zero m, dist_eq_norm] using hε
  · have hgrad_ne : ∀ k : ℕ, ∇ f (A.x k) ≠ 0 := by
      intro k hk
      exact hstop ⟨k, hk⟩
    obtain ⟨μ, hμ, h_angle⟩ := hgap
    exact LineSearch.exact_gradient_tendsto_zero_on_compact_sublevel
      f D A.x A.d A.α μ hD_open h_contDiff (by simpa [A.x_zero] using h_compact) h_mem
      A.isDescentDirectionAt A.exactLineSearch A.update hμ h_angle hgrad_ne

/-- Uniform normalized descent supplies a fixed positive margin below `π / 2`
for the angles of all nonstationary directions with the negative gradients. -/
private theorem hasUniformAngleGap_of_hasUniformDescent (A : ModifiedRun n f)
    (h : A.HasUniformDescent) : A.HasUniformAngleGap := by
  rcases h with ⟨κ, hκ, hestimate⟩
  refine ⟨Real.pi / 2 - Real.arccos (1 / κ), ?_, ?_⟩
  · exact sub_pos.mpr ((Real.arccos_lt_pi_div_two).2 (one_div_pos.mpr hκ))
  · intro k hk
    let θ := InnerProductGeometry.angle (A.d k) (-(∇ f (A.x k)))
    have hgrad_pos : 0 < ‖∇ f (A.x k)‖ := norm_pos_iff.mpr hk
    have hcos_times :
        (1 / κ) * ‖∇ f (A.x k)‖ ≤ Real.cos θ * ‖∇ f (A.x k)‖ := by
      rw [mul_comm (Real.cos θ)]
      simpa only [θ, LineSearch.norm_gradient_mul_cos_angle, neg_div] using hestimate k hk
    have hcos_lower : 1 / κ ≤ Real.cos θ :=
      (mul_le_mul_iff_left₀ hgrad_pos).mp hcos_times
    have hθ_nonneg : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
    have hθ_le_pi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
    have hθ_le_arccos : θ ≤ Real.arccos (1 / κ) := by
      have hcmp := Real.arccos_le_arccos hcos_lower
      rwa [Real.arccos_cos hθ_nonneg hθ_le_pi] at hcmp
    change θ ≤ Real.pi / 2 - (Real.pi / 2 - Real.arccos (1 / κ))
    linarith

end ModifiedRun

/-- The gradients of a modified Newton run with uniform descent tend to zero
when its iterates lie in an open set `D` on which `f` is `C²`, and the
relative sublevel set `D ∩ {x | f x ≤ f A.x0}` is compact. -/
theorem ModifiedRunWithUniformDescent.gradient_tendsto_zero
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : ModifiedRunWithUniformDescent n f)
    (hD_open : IsOpen D)
    (h_contDiff : ContDiffOn ℝ 2 f D)
    (h_compact : IsCompact (D ∩ {x | f x ≤ f A.x0}))
    (h_mem : ∀ k, A.iterates k ∈ D) :
    Tendsto (fun k ↦ ∇ f (A.iterates k)) atTop (𝓝 0) := by
  simpa only [ModifiedRunWithUniformDescent.iterates_apply] using
    A.toModifiedRun.gradient_tendsto_zero_of_angle_gap D hD_open h_contDiff h_compact
      (fun k ↦ by simpa only [ModifiedRunWithUniformDescent.iterates_apply] using h_mem k)
      (A.toModifiedRun.hasUniformAngleGap_of_hasUniformDescent A.hasUniformDescent)

end Newton
