/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.MirrorDescent.BregmanForm
public import ReasLib.Optimization.Algorithms.MirrorDescent.RealIteration
public import ReasLib.Optimization.Algorithms.MirrorDescent.Stepsize
public import ReasLib.Analysis.Calculus.Gradient.LocalExtr
public import ReasLib.Analysis.Convex.StrongConvex
public import ReasLib.Optimization.Algorithms.Subgradient.FundamentalInequality
public import ReasLib.Analysis.Convex.SubgradientNormBound
public import ReasLib.Optimization.BestValue
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-step and finite-horizon bounds for mirror descent

The fundamental inequality bounds the step-size-weighted objective gap by the
decrease in Bregman distance to an optimizer plus a correction proportional to
the squared step size and squared subgradient norm. Summing these inequalities
telescopes the Bregman terms. A uniform subgradient bound then gives a
running-best objective gap estimate, and a constant step size chosen for the
given horizon yields an `O(1 / √(N + 1))` bound.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 9
-/

public section

noncomputable section

open scoped Gradient BigOperators
open InnerProductSpace (toDualMap)
open ReasLib.Optimization.Algorithms

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f ω : E → EReal} {C XStar : Set E} {fOpt σ : ℝ}
variable {x g : ℕ → E} {t : ℕ → ℝ}

/-- Every iterate of a mirror-descent trajectory for the lifted real part of a Bregman potential
lies in the subdifferential domain of the original potential. -/
lemma mirrorDescent_memSubdifferentialDomain
    (hω : IsBregmanPotentialOn ω C σ)
    (h_traj :
      MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (k : ℕ) :
    x k ∈ subdifferential_domain ω := by
  -- Extract a lifted subgradient witness and transport it back to the original potential `ω`.
  have hx_domain :
      x k ∈ subdifferential_domain (Function.toEReal (fun y ↦ (ω y).toReal)) :=
    h_traj.mem_subdifferential_domain k
  rw [mem_subdifferential_domain] at hx_domain
  rw [mem_subdifferential_domain]
  rcases hx_domain with ⟨s, hs⟩
  exact ⟨s, mem_subdifferential_of_mem_subdifferential_toReal hω
    (h_traj.mem_feasible_set k) hs⟩

/-- The linear term in the mirror-descent update preserves the potential’s strong-convexity
modulus `σ` on the feasible set. -/
lemma mirrorDescentUpdateObjective_strongConvexOn
    (hω : IsBregmanPotentialOn ω C σ) (k : ℕ) :
    StrongConvexOn C σ
      (MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k)) := by
  -- The linear term satisfies the convexity inequality with equality.
  refine ⟨hω.strongConvexOn.1, ?_⟩
  intro a ha b hb α β hα hβ hαβ
  have hw := hω.strongConvexOn.2 ha hb hα hβ hαβ
  let v := t k • g k - ∇ (fun z ↦ (ω z).toReal) (x k)
  calc
    MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k)
          (α • a + β • b) =
        (ω (α • a + β • b)).toReal +
          (α * inner ℝ v a + β * inner ℝ v b) := by
            simp [MirrorDescent.mirror_descent_update_objective_apply, v, inner_add_right,
              inner_smul_right, add_comm]
    _ ≤ (α * (ω a).toReal + β * (ω b).toReal -
          α * β * (σ / 2 * ‖a - b‖ ^ (2 : ℕ))) +
          (α * inner ℝ v a + β * inner ℝ v b) := by
            simpa [smul_eq_mul, add_comm, add_left_comm, add_assoc] using
              (add_le_add_right hw (α * inner ℝ v a + β * inner ℝ v b))
    _ = α • MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) a +
          β • MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) b -
          α * β * (σ / 2 * ‖a - b‖ ^ (2 : ℕ)) := by
            simp [MirrorDescent.mirror_descent_update_objective_apply, v, smul_eq_mul]
            ring

/-- The stepsize-weighted pairing at the next mirror-descent iterate is bounded by the
same-base Bregman difference minus a quadratic penalty in the comparison displacement. -/
lemma mirrorDescent_stepPairingNext_le_sameBaseDifference_sub_quadratic
    (hω : IsBregmanPotentialOn ω C σ)
    (h_traj :
      MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (k : ℕ) {u : E} (hu : u ∈ C) :
    t k * inner ℝ (g k) (x (k + 1) - u) ≤
      B[ω] u (x k) - B[ω] (x (k + 1)) (x k) -
        (σ / 2) * ‖u - x (k + 1)‖ ^ (2 : ℕ) := by
  have hxNext : x (k + 1) ∈ C := h_traj.mem_feasible_set (k + 1)
  let c : ℝ := inner ℝ (∇ (fun z ↦ (ω z).toReal) (x k)) (x k) - (ω (x k)).toReal
  have hmin :
      MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) (x (k + 1)) +
          (σ / 2) * ‖u - x (k + 1)‖ ^ (2 : ℕ) ≤
        MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) u := by
    -- Apply the strong-convex minimizer gap to the trajectory minimizer on the feasible set.
    exact
      strongConvexOn_minimizer_quadratic_bound
        (C := C)
        (σ := σ)
        (F := MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k))
        (mirrorDescentUpdateObjective_strongConvexOn
          (ω := ω) (C := C) (x := x) (g := g) (t := t) hω k)
        hω.sigma_pos hxNext hu (h_traj.isMinOn k)
  have hmin' :
      inner ℝ (t k • g k) (x (k + 1)) + B[ω] (x (k + 1)) (x k) +
          (σ / 2) * ‖u - x (k + 1)‖ ^ (2 : ℕ) ≤
        inner ℝ (t k • g k) u + B[ω] u (x k) := by
    -- Rewrite the strong-convexity comparison into the Bregman-form objective and cancel
    -- the common constant offset.
    have hxNext_eq :
        inner ℝ (t k • g k) (x (k + 1)) + B[ω] (x (k + 1)) (x k) =
          MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) (x (k + 1)) +
            c :=
      mirrorDescentSecondProxObjective_eq_update_plusConst_of_mem
        (ω := ω) (C := C) (x := x k) (grad := g k) (y := x (k + 1)) (step := t k) hxNext
    have hu_eq :
        inner ℝ (t k • g k) u + B[ω] u (x k) =
          MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) u + c :=
      mirrorDescentSecondProxObjective_eq_update_plusConst_of_mem
        (ω := ω) (C := C) (x := x k) (grad := g k) (y := u) (step := t k) hu
    calc
      inner ℝ (t k • g k) (x (k + 1)) + B[ω] (x (k + 1)) (x k) +
          (σ / 2) * ‖u - x (k + 1)‖ ^ (2 : ℕ)
          = MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) (x (k + 1)) +
              c + (σ / 2) * ‖u - x (k + 1)‖ ^ (2 : ℕ) := by
                rw [hxNext_eq]
      _ ≤ MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k) u + c := by
            linarith
      _ = inner ℝ (t k • g k) u + B[ω] u (x k) := by
            rw [hu_eq]
  have hpair :
      t k * inner ℝ (g k) (x (k + 1) - u) =
        inner ℝ (t k • g k) (x (k + 1)) - inner ℝ (t k • g k) u := by
    -- The forward pairing is exactly the difference of the two linearized terms.
    calc
      t k * inner ℝ (g k) (x (k + 1) - u)
          = inner ℝ (t k • g k) (x (k + 1) - u) := by
              simpa using
                (inner_smul_left (g k) (x (k + 1) - u) (t k)).symm
      _ = inner ℝ (t k • g k) (x (k + 1)) - inner ℝ (t k • g k) u := by
            rw [inner_sub_right]
  linarith

/-- The stepsize-weighted pairing at the next mirror-descent iterate is bounded by the
same-base Bregman difference for every feasible comparison point. -/
lemma mirrorDescent_stepPairingNext_le_sameBaseDifference
    (hω : IsBregmanPotentialOn ω C σ)
    (h_traj :
      MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (k : ℕ) {u : E} (hu : u ∈ C) :
    t k * inner ℝ (g k) (x (k + 1) - u) ≤
      B[ω] u (x k) - B[ω] (x (k + 1)) (x k) := by
  -- Drop the nonnegative penalty from the quadratic comparison.
  have hquadratic :
      t k * inner ℝ (g k) (x (k + 1) - u) ≤
        B[ω] u (x k) - B[ω] (x (k + 1)) (x k) -
          (σ / 2) * ‖u - x (k + 1)‖ ^ (2 : ℕ) :=
    mirrorDescent_stepPairingNext_le_sameBaseDifference_sub_quadratic
      (f := f) (ω := ω) (C := C) (σ := σ) (x := x) (g := g) (t := t) hω h_traj k hu
  have hpenalty_nonneg : 0 ≤ (σ / 2) * ‖u - x (k + 1)‖ ^ (2 : ℕ) := by
    -- Strong convexity makes the quadratic penalty nonnegative, so removing it weakens the bound.
    have hnorm_sq_nonneg : 0 ≤ ‖u - x (k + 1)‖ ^ (2 : ℕ) := by positivity
    nlinarith [hω.sigma_pos, hnorm_sq_nonneg]
  linarith

/-- If the real part of the potential is ambiently differentiable at each point of its
subdifferential domain, the stepsize-weighted
step-displacement pairing is bounded by the one-step Bregman distance plus the
squared-step correction from Young’s inequality. -/
lemma mirrorDescent_stepDisplacement_le_bregmanCorrection
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_traj :
      MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (k : ℕ) :
    t k * inner ℝ (g k) (x k - x (k + 1)) ≤
      B[ω] (x (k + 1)) (x k) +
        (t k) ^ (2 : ℕ) * ‖g k‖ ^ (2 : ℕ) / (2 * σ) := by
  have hxk : x k ∈ C := h_traj.mem_feasible_set k
  have hxNext : x (k + 1) ∈ C := h_traj.mem_feasible_set (k + 1)
  have hxk_sub : x k ∈ subdifferential_domain ω :=
    mirrorDescent_memSubdifferentialDomain hω h_traj k
  have hB :
      (σ / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) ≤ B[ω] (x (k + 1)) (x k) := by
    exact bregmanDistance_lower_quadratic_bound_of_strongConvexOn hω.strongConvexOn hxNext hxk
      (hω_diff (x k) hxk_sub)
  have hpair :
      t k * inner ℝ (g k) (x k - x (k + 1)) ≤
        t k * ‖g k‖ * ‖x k - x (k + 1)‖ := by
    -- First dominate the inner product by the product of norms.
    have hinner : inner ℝ (g k) (x k - x (k + 1)) ≤ ‖g k‖ * ‖x k - x (k + 1)‖ :=
      real_inner_le_norm _ _
    have hstep_nonneg : 0 ≤ t k := le_of_lt (h_traj.stepsize_pos k)
    nlinarith
  have hyoung :
      t k * ‖g k‖ * ‖x k - x (k + 1)‖ ≤
        (σ / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) +
          (t k) ^ (2 : ℕ) * ‖g k‖ ^ (2 : ℕ) / (2 * σ) := by
    -- Apply Young's inequality after normalizing the displacement norm to the Bregman surface.
    have hnorm_rev : ‖x k - x (k + 1)‖ = ‖x (k + 1) - x k‖ := norm_sub_rev _ _
    have hyoung_aux :
        2 * ‖x (k + 1) - x k‖ * (t k * ‖g k‖) ≤
          σ * ‖x (k + 1) - x k‖ ^ (2 : ℕ) + σ⁻¹ * (t k * ‖g k‖) ^ (2 : ℕ) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        two_mul_le_add_mul_sq (a := ‖x (k + 1) - x k‖) (b := t k * ‖g k‖) hω.sigma_pos
    have hdouble :
        2 * (t k * ‖g k‖ * ‖x k - x (k + 1)‖) ≤
          2 * ((σ / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) +
            (t k) ^ (2 : ℕ) * ‖g k‖ ^ (2 : ℕ) / (2 * σ)) := by
      calc
        2 * (t k * ‖g k‖ * ‖x k - x (k + 1)‖)
            = 2 * ‖x (k + 1) - x k‖ * (t k * ‖g k‖) := by
                rw [hnorm_rev]
                ring
        _ ≤ σ * ‖x (k + 1) - x k‖ ^ (2 : ℕ) + σ⁻¹ * (t k * ‖g k‖) ^ (2 : ℕ) := hyoung_aux
        _ =
            2 * ((σ / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) +
              (t k) ^ (2 : ℕ) * ‖g k‖ ^ (2 : ℕ) / (2 * σ)) := by
                field_simp [pow_two, hω.sigma_pos.ne']
    nlinarith
  linarith

/-- First-order optimality of the mirror-descent update bounds the potential gradient-gap
pairing at the next iterate by the stepsize-weighted subgradient pairing in each feasible
direction. The real part is assumed ambiently differentiable at each point of the potential's
subdifferential domain. -/
lemma mirrorDescentStepVariationalIneq
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_traj :
      MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (k : ℕ) {u : E} (hu : u ∈ C) :
    inner ℝ
        ((∇ (fun z ↦ (ω z).toReal) (x k)) - (∇ (fun z ↦ (ω z).toReal) (x (k + 1))))
        (u - x (k + 1)) ≤
      t k * inner ℝ (g k) (u - x (k + 1)) := by
  let a := x (k + 1)
  have ha : a ∈ C := h_traj.mem_feasible_set (k + 1)
  have haω : a ∈ subdifferential_domain ω := by
    simpa [a] using mirrorDescent_memSubdifferentialDomain hω h_traj (k + 1)
  let v : E := t k • g k - ∇ (fun z ↦ (ω z).toReal) (x k)
  have hlinear : HasFDerivAt (fun z : E ↦ inner ℝ v z)
      (InnerProductSpace.toDual ℝ E v) a :=
    (InnerProductSpace.toDual ℝ E v).hasFDerivAt
  have hpotential : HasFDerivAt (fun z ↦ (ω z).toReal)
      (InnerProductSpace.toDual ℝ E (∇ (fun z ↦ (ω z).toReal) a)) a :=
    (hω_diff a haω).hasGradientAt.hasFDerivAt
  have hupdate : HasFDerivWithinAt
      (MirrorDescent.mirror_descent_update_objective (fun z ↦ (ω z).toReal) (x k) (g k) (t k))
      (InnerProductSpace.toDual ℝ E
        (v + ∇ (fun z ↦ (ω z).toReal) a)) C a := by
    have hadd := (hlinear.add hpotential).hasFDerivWithinAt (s := C)
    simpa [MirrorDescent.mirror_descent_update_objective_apply, v, map_add] using! hadd
  have hnonneg :
      0 ≤ inner ℝ (v + ∇ (fun z ↦ (ω z).toReal) a) (u - a) :=
    mirrorDescentGradientNonnegOfIsMinOn
      (C := C) h_problem.feasible_convex ha hu (h_traj.isMinOn k) hupdate
  dsimp [v, a] at hnonneg ⊢
  rw [inner_add_left, inner_sub_left, real_inner_smul_left] at hnonneg
  rw [inner_sub_left]
  linarith

/-- The stepsize-weighted pairing at the next mirror-descent iterate is bounded by the
three-point Bregman difference for every feasible comparison point. -/
lemma mirrorDescent_stepPairingNext_le_threePointDifference
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_traj :
      MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (k : ℕ) {u : E} (hu : u ∈ C) :
    t k * inner ℝ (g k) (x (k + 1) - u) ≤
      B[ω] u (x k) - B[ω] u (x (k + 1)) - B[ω] (x (k + 1)) (x k) := by
  have hvariational :
      inner ℝ
          ((∇ (fun z ↦ (ω z).toReal) (x k)) - (∇ (fun z ↦ (ω z).toReal) (x (k + 1))))
          (u - x (k + 1)) ≤
        t k * inner ℝ (g k) (u - x (k + 1)) :=
    mirrorDescentStepVariationalIneq
      (f := f) (ω := ω) (C := C) (XStar := XStar) (fOpt := fOpt)
      (σ := σ) (x := x) (g := g) (t := t) h_problem hω hω_diff h_traj k hu
  have hsplit :
      t k * inner ℝ (g k) (x (k + 1) - u) =
        -(t k * inner ℝ (g k) (u - x (k + 1))) := by
    -- Rewrite the forward displacement by reversing the comparison vector.
    rw [show x (k + 1) - u = -(u - x (k + 1)) by abel, inner_neg_right]
    ring
  -- Rewrite the Bregman difference using the three-point identity.
  rw [hsplit, mirrorDescent_targetDrop_eq_neg_threePointPairing]
  nlinarith

/-- For every feasible comparator, the stepsize-weighted pairing at the current mirror-descent
iterate is bounded by the decrease in its Bregman distance plus the squared-step correction
`(t k) ^ 2 * ‖g k‖ ^ 2 / (2 * σ)`. -/
lemma mirrorDescent_stepPairing_le_bregmanDrop
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_traj :
      MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (k : ℕ) {u : E} (hu : u ∈ C) :
    t k * inner ℝ (g k) (x k - u) ≤
      B[ω] u (x k) - B[ω] u (x (k + 1)) +
        (t k) ^ (2 : ℕ) * ‖g k‖ ^ (2 : ℕ) / (2 * σ) := by
  let _ := h_problem
  have hforward :
      t k * inner ℝ (g k) (x (k + 1) - u) ≤
        B[ω] u (x k) - B[ω] u (x (k + 1)) - B[ω] (x (k + 1)) (x k) :=
    mirrorDescent_stepPairingNext_le_threePointDifference
      (f := f) (ω := ω) (C := C) (XStar := XStar) (fOpt := fOpt)
      (σ := σ) (x := x) (g := g) (t := t) h_problem hω hω_diff h_traj k hu
  have hdisplacement :
      t k * inner ℝ (g k) (x k - x (k + 1)) ≤
        B[ω] (x (k + 1)) (x k) +
          (t k) ^ (2 : ℕ) * ‖g k‖ ^ (2 : ℕ) / (2 * σ) :=
    mirrorDescent_stepDisplacement_le_bregmanCorrection
      (f := f) (ω := ω) (C := C) (σ := σ) (x := x) (g := g) (t := t)
      hω hω_diff h_traj k
  have hsplit :
      t k * inner ℝ (g k) (x k - u) =
        t k * inner ℝ (g k) (x (k + 1) - u) +
          t k * inner ℝ (g k) (x k - x (k + 1)) := by
    -- Split the step pairing into the forward comparison term and the displacement term.
    have hdecomp : x k - u = (x (k + 1) - u) + (x k - x (k + 1)) := by
      abel
    rw [hdecomp, inner_add_right]
    ring
  -- The exact forward three-point drop and the displacement correction now assemble directly.
  rw [hsplit]
  linarith

/-- The objective gap to an optimal point is bounded by the pairing of the trajectory’s
selected subgradient with the displacement from that point to the current iterate. -/
lemma mirrorDescent_subgradientGap_le_pairing
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (h_traj :
      MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    {xStar : E} (hxStar : xStar ∈ XStar) (k : ℕ) :
    (f (x k)).toReal - fOpt ≤ inner ℝ (g k) (x k - xStar) := by
  have hsub :=
    h_traj.subgradient_mem k
  rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential,
    mem_subdifferential, is_subgradient_at_coe_iff] at hsub
  have hpointwise :
      (f xStar).toReal ≥ (f (x k)).toReal + inner ℝ (g k) (xStar - x k) :=
    hsub xStar
  have hreverse :
      inner ℝ (g k) (xStar - x k) = -inner ℝ (g k) (x k - xStar) := by
    rw [show xStar - x k = -(x k - xStar) by abel, inner_neg_right]
  -- Substitute the optimal-point value and reorient the displacement toward `xStar`.
  rw [optimal_point_toReal_eq_fOpt h_problem hxStar] at hpointwise
  nlinarith [hpointwise, hreverse]

/-- For a constrained convex problem whose Bregman potential has an ambiently differentiable
real part at every point of its subdifferential domain, each mirror-descent step bounds the
stepsize-weighted objective gap
to any optimal point by the Bregman distance decrease plus `(t k) ^ 2 * ‖g k‖ ^ 2 / (2 * σ)`. -/
theorem mirror_descent_fundamental_inequality
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_traj :
      MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    {xStar : E} (hxStar : xStar ∈ XStar) (k : ℕ) :
    t k * ((f (x k)).toReal - fOpt) ≤
      B[ω] xStar (x k) - B[ω] xStar (x (k + 1)) +
        (t k) ^ (2 : ℕ) * ‖g k‖ ^ (2 : ℕ) / (2 * σ) := by
  have hxStar_data : xStar ∈ C ∧ IsMinOn f C xStar := by
    simpa [h_problem.optimal_set_eq] using hxStar
  have hgap :
      (f (x k)).toReal - fOpt ≤ inner ℝ (g k) (x k - xStar) :=
    mirrorDescent_subgradientGap_le_pairing
      (f := f) (ω := ω) (C := C) (XStar := XStar) (fOpt := fOpt)
      (x := x) (g := g) (t := t) h_problem h_traj hxStar k
  have hstep :
      t k * inner ℝ (g k) (x k - xStar) ≤
        B[ω] xStar (x k) - B[ω] xStar (x (k + 1)) +
          (t k) ^ (2 : ℕ) * ‖g k‖ ^ (2 : ℕ) / (2 * σ) :=
    mirrorDescent_stepPairing_le_bregmanDrop
      (f := f) (ω := ω) (C := C) (XStar := XStar) (fOpt := fOpt)
      (σ := σ) (x := x) (g := g) (t := t) h_problem hω hω_diff h_traj k hxStar_data.1
  -- Multiply the subgradient-gap inequality by the positive stepsize and then plug it into the
  -- generic one-step comparison inequality.
  nlinarith [h_traj.stepsize_pos k, hgap, hstep]

omit [CompleteSpace E] in
/-- At an effective-domain point, the Riesz functional of a Euclidean subgradient of the
real part of a proper extended-real objective is an algebraic subgradient of the objective. -/
private lemma toDualMap_mem_subdifferential_of_mem_euclideanSubdifferentialAt_toReal
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    {y v : E} (hy : y ∈ effective_domain f)
    (hv : v ∈ euclideanSubdifferentialAt (fun z ↦ (f z).toReal) y) :
    (toDualMap ℝ E v : Module.Dual ℝ E) ∈ subdifferential f y := by
  exact mem_subdifferential_of_mem_subdifferential_toReal_of_isProper
    h_problem.toIsProperExtendedRealFunction hy
    (mem_strongDualSubdifferential.mp (mem_euclideanSubdifferentialAt_iff.mp hv))

/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

/-- Every selected Euclidean subgradient of a constrained mirror-descent trajectory has norm
at most the uniform bound on subgradients of the objective over the feasible set. -/
theorem ReasLib.Optimization.Algorithms.MirrorDescent.selected_subgradient_norm_le
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (h_bound : SubgradientNormBoundOn f C)
    (h_traj :
      MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (n : ℕ) :
    ‖g n‖ ≤ h_bound.L_f := by
  -- Convert the Euclidean selected subgradient into the owner strong-dual subgradient surface.
  have hx_feasible : x n ∈ C :=
    h_traj.mem_feasible_set n
  have hx_dom : x n ∈ effective_domain f := by
    exact interior_subset (h_problem.feasible_subset_interior_effective_domain hx_feasible)
  have hstrong :
      (toDualMap ℝ E (g n) : Module.Dual ℝ E) ∈ subdifferential f (x n) :=
    toDualMap_mem_subdifferential_of_mem_euclideanSubdifferentialAt_toReal
      (h_problem := h_problem) hx_dom
      (h_traj.subgradient_mem n)
  simpa [mem_strongDualSubdifferential] using h_bound.norm_le hx_feasible hstrong

/-- For a constrained mirror-descent trajectory, the stepsize-weighted objective gap
through iteration `N` is bounded by the initial Bregman distance to any optimizer plus
the sum of `(t n)^2 * ‖g n‖^2 / (2 * σ)` over the prefix. The real part of the potential
is differentiable on its subdifferential domain. -/
theorem mirror_descent_weighted_gap_sum_le_with_norm_correction
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_traj :
      MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    {xStar : E} (hxStar : xStar ∈ XStar)
    (N : ℕ) :
    Finset.sum (Finset.range (N + 1)) (fun n ↦ t n * ((f (x n)).toReal - fOpt)) ≤
      B[ω] xStar (x 0) +
        (1 / (2 * σ)) *
          Finset.sum (Finset.range (N + 1))
            (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) := by
  have hpointwise :
      ∀ n ∈ Finset.range (N + 1),
        t n * ((f (x n)).toReal - fOpt) ≤
          B[ω] xStar (x n) - B[ω] xStar (x (n + 1)) +
            ((t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) / (2 * σ) := by
    intro n hn
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      mirror_descent_fundamental_inequality
        (h_problem := h_problem) (hω := hω) (hω_diff := hω_diff)
        (h_traj := h_traj) hxStar n
  have hsum_le := Finset.sum_le_sum hpointwise
  have hsplit :
      Finset.sum (Finset.range (N + 1))
        (fun n ↦
          (B[ω] xStar (x n) - B[ω] xStar (x (n + 1))) +
            ((t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) / (2 * σ)) =
        Finset.sum (Finset.range (N + 1))
            (fun n ↦ B[ω] xStar (x n) - B[ω] xStar (x (n + 1))) +
          Finset.sum (Finset.range (N + 1))
            (fun n ↦ ((t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) / (2 * σ)) := by
    -- Separate the Bregman telescope from the norm-correction prefix.
    rw [Finset.sum_add_distrib]
  calc
    Finset.sum (Finset.range (N + 1)) (fun n ↦ t n * ((f (x n)).toReal - fOpt))
      ≤ Finset.sum (Finset.range (N + 1))
          (fun n ↦
            (B[ω] xStar (x n) - B[ω] xStar (x (n + 1))) +
              ((t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) / (2 * σ)) := hsum_le
    _ =
        Finset.sum (Finset.range (N + 1))
            (fun n ↦ B[ω] xStar (x n) - B[ω] xStar (x (n + 1))) +
          Finset.sum (Finset.range (N + 1))
            (fun n ↦ ((t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) / (2 * σ)) := hsplit
    _ = (B[ω] xStar (x 0) - B[ω] xStar (x (N + 1))) +
          Finset.sum (Finset.range (N + 1))
            (fun n ↦ ((t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) / (2 * σ)) := by
          rw [Finset.sum_range_sub' (fun n ↦ B[ω] xStar (x n)) (N + 1)]
    _ ≤ B[ω] xStar (x 0) +
          Finset.sum (Finset.range (N + 1))
            (fun n ↦ ((t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) / (2 * σ)) := by
          have hxStar_data : xStar ∈ C ∧ IsMinOn f C xStar := by
            simpa [h_problem.optimal_set_eq] using hxStar
          have htail_nonneg :
              0 ≤ B[ω] xStar (x (N + 1)) := by
            have hdiff := hω_diff _ (mirrorDescent_memSubdifferentialDomain hω h_traj (N + 1))
            have hquad := bregmanDistance_lower_quadratic_bound_of_strongConvexOn
              hω.strongConvexOn hxStar_data.1 (h_traj.mem_feasible_set (N + 1)) hdiff
            exact le_trans
              (mul_nonneg (div_nonneg hω.sigma_pos.le (by norm_num)) (sq_nonneg _))
              hquad
          linarith
    _ = B[ω] xStar (x 0) +
          (1 / (2 * σ)) *
            Finset.sum (Finset.range (N + 1))
              (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) := by
          simp [div_eq_mul_inv, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

/-- For a constrained mirror-descent trajectory, the weighted sum of squared selected
subgradient norms is bounded by the same sum with each squared norm replaced by the square
of the uniform cap `h_bound.L_f`, with both sums scaled by `1 / (2 * σ)`. -/
private lemma mirrorDescentNormCorrection_le_uniformBound
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (h_bound : SubgradientNormBoundOn f C)
    (h_traj :
      MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (N : ℕ) :
    (1 / (2 * σ)) *
        Finset.sum (Finset.range (N + 1))
          (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) ≤
      (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) *
        Finset.sum (Finset.range (N + 1)) (fun n ↦ (t n) ^ (2 : ℕ)) := by
  have hsum_le :
      Finset.sum (Finset.range (N + 1))
          (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) ≤
        Finset.sum (Finset.range (N + 1))
          (fun n ↦ (t n) ^ (2 : ℕ) * h_bound.L_f ^ (2 : ℕ)) := by
    -- Bound each squared norm by the uniform subgradient-norm cap.
    refine Finset.sum_le_sum ?_
    intro n hn
    have hnorm_le :=
      MirrorDescent.selected_subgradient_norm_le
        (f := f) (ω := ω) (C := C) (XStar := XStar) (fOpt := fOpt)
        (x := x) (g := g) (t := t) h_problem h_bound h_traj n
    have hsq_le : ‖g n‖ ^ (2 : ℕ) ≤ h_bound.L_f ^ (2 : ℕ) := by
      have hnorm_nonneg : 0 ≤ ‖g n‖ := norm_nonneg _
      have hLf_nonneg : 0 ≤ h_bound.L_f := le_of_lt h_bound.L_f_pos
      nlinarith
    exact mul_le_mul_of_nonneg_left hsq_le (sq_nonneg (t n))
  have hcoeff_nonneg : 0 ≤ 1 / (2 * σ) := by
    have htwoσ_pos : 0 < 2 * σ := by
      nlinarith [hω.sigma_pos]
    exact le_of_lt (one_div_pos.mpr htwoσ_pos)
  have hsum_factor :
      Finset.sum (Finset.range (N + 1))
          (fun n ↦ (t n) ^ (2 : ℕ) * h_bound.L_f ^ (2 : ℕ)) =
        Finset.sum (Finset.range (N + 1)) (fun n ↦ (t n) ^ (2 : ℕ)) *
          h_bound.L_f ^ (2 : ℕ) := by
    exact
      (Finset.sum_mul (Finset.range (N + 1)) (fun n ↦ (t n) ^ (2 : ℕ))
        (h_bound.L_f ^ (2 : ℕ))).symm
  calc
    (1 / (2 * σ)) *
        Finset.sum (Finset.range (N + 1))
          (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ))
      ≤ (1 / (2 * σ)) *
          Finset.sum (Finset.range (N + 1))
            (fun n ↦ (t n) ^ (2 : ℕ) * h_bound.L_f ^ (2 : ℕ)) := by
              exact mul_le_mul_of_nonneg_left hsum_le hcoeff_nonneg
    _ = (1 / (2 * σ)) *
          (Finset.sum (Finset.range (N + 1)) (fun n ↦ (t n) ^ (2 : ℕ)) *
            h_bound.L_f ^ (2 : ℕ)) := by
          rw [hsum_factor]
    _ = (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) *
          Finset.sum (Finset.range (N + 1)) (fun n ↦ (t n) ^ (2 : ℕ)) := by
          ring

/-- The running-best objective gap times the stepsize sum is at most the stepsize-weighted
sum of the objective gaps over the same mirror-descent prefix. -/
private lemma bestAchievedGap_mul_prefixSum_le
    (h_traj :
      MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (N : ℕ) :
    (Finset.sum (Finset.range (N + 1)) (fun n ↦ t n)) *
        (best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt) ≤
      Finset.sum (Finset.range (N + 1)) (fun n ↦ t n * ((f (x n)).toReal - fOpt)) := by
  have h_stepsize_nonneg : ∀ n, 0 ≤ t n := fun n ↦
    le_of_lt (h_traj.stepsize_pos n)
  calc
    (Finset.sum (Finset.range (N + 1)) (fun n ↦ t n)) *
        (best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt)
      = Finset.sum (Finset.range (N + 1))
          (fun n ↦ t n * (best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt)) := by
            rw [Finset.sum_mul]
    _ ≤ Finset.sum (Finset.range (N + 1)) (fun n ↦ t n * ((f (x n)).toReal - fOpt)) := by
          refine Finset.sum_le_sum ?_
          intro n hn
          have hbest_le :
              best_achieved_function_value (fun y ↦ (f y).toReal) x N ≤ (f (x n)).toReal :=
            best_achieved_function_value_le_objective_value
              (fun y ↦ (f y).toReal) x N n hn
          exact
            mul_le_mul_of_nonneg_left
              (sub_le_sub_right hbest_le fOpt)
              (h_stepsize_nonneg n)

/-- For a constrained mirror-descent trajectory with a uniform subgradient norm bound
`L_f = h_bound.L_f` on the feasible set, the stepsize-weighted objective gap through
iteration `N` is at most `B[ω] xStar (x 0)` plus `L_f^2 / (2 * σ)` times the sum
of squared stepsizes. This holds for any optimizer `xStar` when the real part of the
Bregman potential is differentiable on its subdifferential domain. -/
theorem mirror_descent_weighted_objective_gap_sum_le
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_bound : SubgradientNormBoundOn f C)
    (h_traj :
      MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    {xStar : E} (hxStar : xStar ∈ XStar)
    (N : ℕ) :
    Finset.sum (Finset.range (N + 1)) (fun k ↦ t k * ((f (x k)).toReal - fOpt)) ≤
      B[ω] xStar (x 0) +
        (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) *
          Finset.sum (Finset.range (N + 1)) (fun k ↦ (t k) ^ (2 : ℕ)) := by
  -- Start from the exact correction term and dominate each `‖g k‖²` by the uniform bound `L_f²`.
  have hbase :=
    mirror_descent_weighted_gap_sum_le_with_norm_correction
      (h_problem := h_problem) (hω := hω) (hω_diff := hω_diff)
      (h_traj := h_traj) hxStar N
  have hcorr_le :
      (1 / (2 * σ)) *
          Finset.sum (Finset.range (N + 1))
            (fun n ↦ (t n) ^ (2 : ℕ) * ‖g n‖ ^ (2 : ℕ)) ≤
        (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) *
          Finset.sum (Finset.range (N + 1)) (fun n ↦ (t n) ^ (2 : ℕ)) :=
    mirrorDescentNormCorrection_le_uniformBound
      (f := f) (ω := ω) (C := C) (XStar := XStar) (fOpt := fOpt)
      (x := x) (g := g) (t := t) h_problem hω h_bound h_traj N
  exact hbase.trans <| by
    simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hcorr_le (B[ω] xStar (x 0))

/-- For a constrained mirror-descent trajectory with positive stepsizes and a uniform
subgradient norm bound `L_f = h_bound.L_f` on the feasible set, the running-best gap
through iteration `N` is at most the initial Bregman distance to any optimizer plus
`L_f^2 / (2 * σ)` times the sum of squared stepsizes, divided by the sum of the
stepsizes over the same prefix. The real part of the Bregman potential is differentiable
on its subdifferential domain. -/
theorem mirror_descent_best_value_gap_le
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_bound : SubgradientNormBoundOn f C)
    (h_traj :
      MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    {xStar : E} (hxStar : xStar ∈ XStar)
    (N : ℕ) :
    best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt ≤
      (B[ω] xStar (x 0) +
          (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) *
            Finset.sum (Finset.range (N + 1)) (fun k ↦ (t k) ^ (2 : ℕ))) /
        Finset.sum (Finset.range (N + 1)) (fun k ↦ t k) := by
  have hprefix_pos :
      0 < Finset.sum (Finset.range (N + 1)) (fun n ↦ t n) := by
    exact Finset.sum_pos (fun n _ ↦ h_traj.stepsize_pos n) ⟨0, by simp⟩
  have hbest_weighted :
      (Finset.sum (Finset.range (N + 1)) (fun n ↦ t n)) *
          (best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt) ≤
        Finset.sum (Finset.range (N + 1)) (fun n ↦ t n * ((f (x n)).toReal - fOpt)) := by
    -- Turn the prefix minimum property of `best_achieved_function_value` into a weighted bound.
    exact bestAchievedGap_mul_prefixSum_le
      (f := f) (ω := ω) (C := C) (x := x) (g := g) (t := t) h_traj N
  have hweighted :=
    mirror_descent_weighted_objective_gap_sum_le
      (h_problem := h_problem) (hω := hω) (hω_diff := hω_diff)
      (h_bound := h_bound) (h_traj := h_traj) hxStar N
  have hmain :
      (Finset.sum (Finset.range (N + 1)) (fun n ↦ t n)) *
          (best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt) ≤
        B[ω] xStar (x 0) +
          (h_bound.L_f ^ (2 : ℕ) / (2 * σ)) *
            Finset.sum (Finset.range (N + 1)) (fun n ↦ (t n) ^ (2 : ℕ)) := by
    -- The summed weighted-gap theorem is the exact numerator bound needed here.
    exact hbest_weighted.trans hweighted
  -- Divide by the strictly positive prefix sum to isolate the running-best gap.
  rw [le_div_iff₀ hprefix_pos]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hmain

/-- For a constrained mirror-descent trajectory with a Bregman potential of modulus `σ`
whose real part is differentiable on its subdifferential domain, let `L_f` bound the
subgradient norms on the feasible set and let `Theta0` bound the initial Bregman distance
to an optimizer. If the steps through iteration `N` follow the uniform fixed-iteration
schedule with coefficient `L_f ^ 2 / (2 * σ)`, the running-best objective gap is at most
`L_f * √(2 * Theta0) / √(σ * (N + 1))`. -/
theorem mirror_descent_best_value_gap_le_one_div_sqrt_of_uniform_steps
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_bound : SubgradientNormBoundOn f C)
    (h_traj :
      MirrorDescent.is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (Theta0 : ℝ)
    {xStar : E} (hxStar : xStar ∈ XStar)
    {N : ℕ}
    (h_bregman_upper : B[ω] xStar (x 0) ≤ Theta0)
    (h_stepsize :
      (fun n : Fin (N + 1) ↦ t n) =
        fixed_iteration_uniform_steps (Fin (N + 1)) Theta0 (h_bound.L_f ^ 2 / (2 * σ))) :
    best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt ≤
      h_bound.L_f * Real.sqrt (2 * Theta0) / Real.sqrt (σ * (N + 1 : ℝ)) := by
  let β : ℝ := h_bound.L_f ^ 2 / (2 * σ)
  have hβ : 0 < β := by
    -- The fixed-horizon coefficient is positive from the Lipschitz and strong-convexity moduli.
    dsimp [β]
    exact div_pos
      (by simpa [pow_two] using mul_pos h_bound.L_f_pos h_bound.L_f_pos)
      (mul_pos (by norm_num) hω.sigma_pos)
  have hstep_pos : ∀ k, 0 < t k :=
    MirrorDescent.is_mirror_descent_trajectory.stepsize_pos h_traj
  have hTheta0_pos : 0 < Theta0 :=
    theta0_pos_of_prefix_eq_fixedIterationUniformSteps
      h_bound.L_f_pos hω.sigma_pos (hstep_pos 0) h_stepsize
  have hsum_pos : 0 < Finset.sum (Finset.range (N + 1)) (fun k ↦ t k) := by
    -- A prefix sum of positive steps is positive.
    have hmem : 0 ∈ Finset.range (N + 1) := by simp
    have hle :
        t 0 ≤ Finset.sum (Finset.range (N + 1)) (fun k ↦ t k) := by
      simpa using
        Finset.single_le_sum (fun k hk ↦ le_of_lt (hstep_pos k)) hmem
    exact lt_of_lt_of_le (hstep_pos 0) hle
  have hnum_le :
      B[ω] xStar (x 0) +
          β * Finset.sum (Finset.range (N + 1)) (fun k ↦ t k ^ (2 : ℕ))
        ≤
      Theta0 + β * Finset.sum (Finset.range (N + 1)) (fun k ↦ t k ^ (2 : ℕ)) := by
    -- Replace the Bregman diameter by the prescribed upper bound `Theta0`.
    simpa [β] using add_le_add_right h_bregman_upper
      (β * Finset.sum (Finset.range (N + 1)) (fun k ↦ t k ^ (2 : ℕ)))
  have h_prefix_objective :
      (Theta0 + β * Finset.sum (Finset.range (N + 1)) (fun k ↦ t k ^ (2 : ℕ))) /
          Finset.sum (Finset.range (N + 1)) (fun k ↦ t k) =
        fixed_iteration_objective Theta0 β (fun n : Fin (N + 1) ↦ t n) := by
    -- Convert the prefix sums into the `Fin`-indexed objective.
    have hsq :
        (∑ k : Fin (N + 1), t k ^ (2 : ℕ)) =
          Finset.sum (Finset.range (N + 1)) (fun k ↦ t k ^ (2 : ℕ)) := by
      simpa using (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ t k ^ (2 : ℕ)) (N + 1))
    have hsum :
        (∑ k : Fin (N + 1), t k) =
          Finset.sum (Finset.range (N + 1)) (fun k ↦ t k) := by
      simpa using (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ t k) (N + 1))
    rw [fixed_iteration_objective, hsq, hsum]
  -- Normalize the quotient bound to the finite-horizon objective before evaluating it.
  calc
    best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt
        ≤
          (B[ω] xStar (x 0) +
              β * Finset.sum (Finset.range (N + 1)) (fun k ↦ t k ^ (2 : ℕ))) /
            Finset.sum (Finset.range (N + 1)) (fun k ↦ t k) := by
            simpa [β] using
              mirror_descent_best_value_gap_le h_problem hω hω_diff h_bound h_traj hxStar N
    _ ≤
        (Theta0 + β * Finset.sum (Finset.range (N + 1)) (fun k ↦ t k ^ (2 : ℕ))) /
          Finset.sum (Finset.range (N + 1)) (fun k ↦ t k) := by
          exact div_le_div_of_nonneg_right hnum_le hsum_pos.le
    _ =
        fixed_iteration_objective Theta0 β (fun n : Fin (N + 1) ↦ t n) := by
          exact h_prefix_objective
    _ =
        fixed_iteration_objective Theta0 β
          (fixed_iteration_uniform_steps (Fin (N + 1)) Theta0 β) := by
          rw [h_stepsize]
    _ = 2 * Real.sqrt (Theta0 * β / (N + 1 : ℝ)) := by
          simpa [β, Fintype.card_fin] using
            fixed_iteration_objective_uniform_step_value (ι := Fin (N + 1))
              (α := Theta0) (β := β) hTheta0_pos hβ
    _ = h_bound.L_f * Real.sqrt (2 * Theta0) / Real.sqrt (σ * (N + 1 : ℝ)) := by
          simpa [β] using
            mirrorDescentUniformObjectiveValueEqTextbookBound
              Theta0 h_bound.L_f σ N hTheta0_pos h_bound.L_f_pos hω.sigma_pos

/-- For a constrained mirror-descent trajectory with a Bregman potential of modulus `σ`
whose real part is differentiable on its subdifferential domain, let `L_f` bound the
subgradient norms on the feasible set and let `Theta0` bound the initial Bregman distance
to an optimizer. If the first `N + 1` steps all equal
`√(2 * Theta0 * σ) / (L_f * √(N + 1))`, the running-best objective gap through iteration
`N` is at most `L_f * √(2 * Theta0) / √(σ * (N + 1))`. -/
theorem mirror_descent_best_value_gap_le_one_div_sqrt_of_constant_stepsizes
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (hω : IsBregmanPotentialOn ω C σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_bound : SubgradientNormBoundOn f C)
    (h_traj :
      MirrorDescent.is_mirror_descent_trajectory (fun y ↦ (f y).toReal) (fun y ↦ (ω y).toReal) C x g t)
    (Theta0 : ℝ)
    {xStar : E} (hxStar : xStar ∈ XStar)
    {N : ℕ}
    (h_bregman_upper : B[ω] xStar (x 0) ≤ Theta0)
    (h_stepsize :
      (fun n : Fin (N + 1) ↦ t n) =
        mirror_descent_textbook_stepsize Theta0 h_bound.L_f σ N) :
    best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt ≤
      h_bound.L_f * Real.sqrt (2 * Theta0) / Real.sqrt (σ * (N + 1 : ℝ)) := by
  have h_uniform_steps :
      (fun n : Fin (N + 1) ↦ t n) =
        fixed_iteration_uniform_steps (Fin (N + 1)) Theta0 (h_bound.L_f ^ 2 / (2 * σ)) := by
    -- Rewrite the textbook steps as the uniform fixed-iteration schedule.
    calc
      (fun n : Fin (N + 1) ↦ t n)
          = mirror_descent_textbook_stepsize Theta0 h_bound.L_f σ N := h_stepsize
      _ =
          fixed_iteration_uniform_steps (Fin (N + 1)) Theta0 (h_bound.L_f ^ 2 / (2 * σ)) := by
            symm
            exact fixed_iteration_uniform_steps_eq_mirror_descent_textbook_stepsize
              Theta0 h_bound.L_f σ N h_bound.L_f_pos hω.sigma_pos
  -- Apply the uniform-step bound after rewriting the schedule.
  exact mirror_descent_best_value_gap_le_one_div_sqrt_of_uniform_steps
    h_problem hω hω_diff h_bound h_traj Theta0 hxStar h_bregman_upper h_uniform_steps

end

end
