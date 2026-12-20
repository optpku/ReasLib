/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.Block
import ReasLib.Optimization.Algorithms.ProximalGradient.BlockDescent
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Pathwise randomized block proximal-gradient iteration

A realized block schedule defines a recursion that replaces just the sampled coordinate
at each step. The iterate depends only on the schedule prefix used so far, and the
recursion can restart at any iterate with the shifted schedule.

Starting in the effective domain of the separable penalty, the updates remain in that
domain and satisfy a one-step objective decrease bound in terms of the selected block
gradient mapping. The coordinatewise residual collects the mappings for all blocks.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 11.
-/

@[expose] public section

noncomputable section

open scoped Gradient BlockUpdate

universe u v

section

variable {ι : Type u} {Ei : ι → Type v}
variable [Fintype ι]
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [∀ i, ProperSpace (Ei i)]
variable {Li : (i : ι) → PosReal}

variable {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
variable {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
variable {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}

/-- A pathwise randomized block proximal-gradient recursion: from an initial point `x0` and a realized sequence
`sampled_block k = i_k` of block indices, the randomized block proximal-gradient iterates satisfy
`x^0 = x0` and
`x^{k+1} = block_coordinate_update x^k i_k (T_{L_{i_k}}^{i_k}(x^k) - x^k_{i_k})`.

The recursion uses the supplied block-proximal-gradient problem and positive block constants; any
interior-domain condition on the initial point is a separate hypothesis of later results. -/
def randomized_block_proximal_gradient_method
    (hproblem : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x0 : (i : ι) → Ei i) (sampled_block : ℕ → ι) :
    ℕ → ((i : ι) → Ei i)
  | 0 => x0
  | k + 1 =>
      let xk := randomized_block_proximal_gradient_method hproblem x0 sampled_block k
      let ik := sampled_block k
      block_coordinate_update
        xk
        ik
        (hproblem.prox_point (Li ik) ik xk - xk ik)

/-- The RBPG iterate sequence starts at the prescribed initial point `x^0`. -/
@[simp] theorem randomized_block_proximal_gradient_method_zero
    (hproblem : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x0 : (i : ι) → Ei i) (sampled_block : ℕ → ι) :
    randomized_block_proximal_gradient_method hproblem x0 sampled_block 0 = x0 :=
  rfl

/-- At step `k`, the next RBPG iterate is obtained by applying the realized one-block update in
the sampled block `i_k = sampled_block k`. -/
theorem randomized_block_proximal_gradient_method_succ
    (hproblem : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x0 : (i : ι) → Ei i) (sampled_block : ℕ → ι) (k : ℕ) :
    randomized_block_proximal_gradient_method hproblem x0 sampled_block (k + 1) =
      block_coordinate_update
        (randomized_block_proximal_gradient_method hproblem x0 sampled_block k)
        (sampled_block k)
        (hproblem.prox_point
            (Li (sampled_block k))
            (sampled_block k)
            (randomized_block_proximal_gradient_method hproblem x0 sampled_block k) -
          (randomized_block_proximal_gradient_method hproblem x0 sampled_block k)
            (sampled_block k)) :=
  rfl

/-- An iterate at time `n + m` is obtained by restarting from the iterate at time `n`
and following the realized block schedule shifted by `n` for `m` steps. -/
lemma rbpgIterate_add_eq_restart
    (hcore : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (z : (i : ι) → Ei i) (schedule : ℕ → ι) (n m : ℕ) :
    randomized_block_proximal_gradient_method hcore z schedule (n + m) =
      randomized_block_proximal_gradient_method hcore
        (randomized_block_proximal_gradient_method hcore z schedule n)
        (fun t ↦ schedule (n + t)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
      change randomized_block_proximal_gradient_method hcore z schedule (n + m + 1) = _
      rw [randomized_block_proximal_gradient_method_succ, ih,
        randomized_block_proximal_gradient_method_succ]

/-- Realized schedules that agree on the first `n` blocks give the same iterate at time `n`
from any common starting point. -/
lemma rbpgIterate_eq_of_core_prefix_eq
    (hcore : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (z : (i : ι) → Ei i) {schedule₁ schedule₂ : ℕ → ι} {n : ℕ}
    (hprefix : ∀ t < n, schedule₁ t = schedule₂ t) :
    randomized_block_proximal_gradient_method hcore z schedule₁ n =
      randomized_block_proximal_gradient_method hcore z schedule₂ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hprev := ih fun t ht ↦ hprefix t (Nat.lt_trans ht (Nat.lt_succ_self n))
      rw [randomized_block_proximal_gradient_method_succ,
        randomized_block_proximal_gradient_method_succ, hprefix n (Nat.lt_succ_self n), hprev]

/-- A realized one-block proximal-gradient update equals the current iterate minus the
stepsize-scaled injected block gradient mapping. -/
theorem block_coordinate_update_eq_sub_block_partial_gradient_mapping
    (hproblem : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (xk : (i : ι) → Ei i) (ik : ι) :
    block_coordinate_update xk ik
      (hproblem.prox_point (Li ik) ik xk - xk ik) =
      xk - (1 / (Li ik : ℝ)) • 𝒰[ik] (hproblem.gradient_mapping (Li ik) ik xk) := by
  classical
  ext j
  by_cases hj : j = ik
  · subst j
    have hLi_ne : (Li ik : ℝ) ≠ 0 := ne_of_gt (Li ik).2
    have hinv_mul : (1 / (Li ik : ℝ)) * (Li ik : ℝ) = 1 := by
      field_simp [hLi_ne]
    calc
      block_coordinate_update xk ik
          (hproblem.prox_point (Li ik) ik xk - xk ik) ik
        = (hproblem.prox_point (Li ik) ik xk - xk ik) + xk ik := by
            simp [block_coordinate_update, add_comm]
      _ = hproblem.prox_point (Li ik) ik xk := sub_add_cancel _ _
      _ = xk ik - (1 / (Li ik : ℝ)) • (hproblem.gradient_mapping (Li ik) ik xk) := by
            change hproblem.prox_point (Li ik) ik xk =
              xk ik - (1 / (Li ik : ℝ)) • hproblem.gradient_mapping (Li ik) ik xk
            rw [hproblem.gradient_mapping_def, smul_smul, hinv_mul, one_smul]
            exact (sub_sub_cancel (xk ik) (hproblem.prox_point (Li ik) ik xk)).symm
      _ = (xk - (1 / (Li ik : ℝ)) • 𝒰[ik] (hproblem.gradient_mapping (Li ik) ik xk)) ik := by
            simp
  · simp [block_coordinate_update, hj]

/-- The successor of the randomized block proximal-gradient iteration is the current
iterate minus the injected residual at the realized sampled block. -/
theorem succ_eq_sub_block_partial_gradient_mapping
    (hproblem : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x0 : (i : ι) → Ei i) (sampled_block : ℕ → ι) (k : ℕ) :
    randomized_block_proximal_gradient_method hproblem x0 sampled_block (k + 1) =
      randomized_block_proximal_gradient_method hproblem x0 sampled_block k -
        (1 / (Li (sampled_block k) : ℝ)) •
          𝒰[sampled_block k]
            (hproblem.gradient_mapping (Li (sampled_block k)) (sampled_block k)
              (randomized_block_proximal_gradient_method hproblem x0 sampled_block k)) := by
  simpa [randomized_block_proximal_gradient_method_succ] using
    block_coordinate_update_eq_sub_block_partial_gradient_mapping
      hproblem
      (randomized_block_proximal_gradient_method hproblem x0 sampled_block k)
      (sampled_block k)

end

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [∀ i, ProperSpace (Ei i)]
variable {Li : (i : ι) → PosReal}

variable {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
variable {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
variable {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}

namespace IsBlockProximalGradientProblem

variable (hproblem : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
variable (x0 : effective_domain (separableSum g))
variable (sampled_block : ℕ → ι)

/-- A realized randomized block proximal-gradient update preserves the effective domain of
the block-separable regularizer. -/
private lemma randomizedBlockProximalGradientStepMemEffectiveDomain
    (k : ℕ) {xk : (j : ι) → Ei j} (hxk : xk ∈ effective_domain (separableSum g)) :
    block_coordinate_update xk (sampled_block k)
      (hproblem.prox_point (Li (sampled_block k)) (sampled_block k) xk - xk (sampled_block k)) ∈
        effective_domain (separableSum g) := by
  let xkEff : effective_domain (separableSum g) := ⟨xk, hxk⟩
  -- Package the raw iterate as a subtype so the arbitrary-block domain-preservation theorem applies.
  simpa [xkEff] using
    IsBlockProximalGradientProblem.block_coordinate_update_prox_point_mem_effective_domain
      hproblem
      (Li (sampled_block k))
      xkEff
      (sampled_block k)

-- Proof sketch: argue by induction on `k`. The base case is `x0.2`. For the inductive step,
-- `x[k + 1]` is obtained from `x[k]` by one realized RBPG update, and
-- `block_coordinate_update_prox_point_mem_effective_domain` preserves the effective domain of the
-- block-separable regularizer.
/-- Every randomized block proximal-gradient iterate remains in the effective domain of the
block-separable regularizer when the initial point lies in that domain. -/
theorem randomized_block_proximal_gradient_iterate_mem_effective_domain
    (k : ℕ) :
    randomized_block_proximal_gradient_method
        hproblem
        (hproblem.interior_effective_domain_point x0)
        sampled_block
        k ∈
      effective_domain (separableSum g) := by
  induction k with
  | zero =>
      -- The initial iterate is exactly the given starting point in the effective domain.
      exact x0.2
  | succ k ih =>
      -- Rewrite the next iterate as one realized RBPG update and propagate domain membership.
      rw [randomized_block_proximal_gradient_method_succ]
      exact randomizedBlockProximalGradientStepMemEffectiveDomain hproblem sampled_block k ih

end IsBlockProximalGradientProblem

namespace RandomizedBlockProximalGradientAssumptions

variable (hproblem : RandomizedBlockProximalGradientAssumptions f g block_gradient XStar FOpt Li)
variable (x0 : effective_domain (separableSum g))
variable (sampled_block : ℕ → ι)

-- Proof sketch: combine the iterate-domain theorem with the one-block sufficient-decrease theorem
-- `IsBlockProximalGradientProblem.block_partial_gradient_sufficient_decrease_of_block_lipschitz`
-- specialized to the current iterate `x[k]` and the realized sampled block
-- `i_k = sampled_block k`. The convexity input is supplied by
-- `effective_domain_convex_of_is_convex_function hproblem.f_convex`, and the resulting one-step
-- update agrees with `x[k + 1]` by `randomized_block_proximal_gradient_method_succ`.
/-- Along any realized randomized block proximal-gradient sample path, each step decreases
the composite objective by at least `(1 / (2 L_{i_k})) ‖G^{i_k}_{L_{i_k}}(x^k)‖^2`, where `i_k`
is the sampled block and `L_{i_k}` is its Lipschitz constant. -/
theorem randomized_block_proximal_gradient_sufficient_decrease
    (k : ℕ) :
    (f + separableSum g)
        (randomized_block_proximal_gradient_method
          hproblem.toIsBlockProximalGradientProblem
          (hproblem.interior_effective_domain_point x0)
          sampled_block
          k) -
      (f + separableSum g)
        (randomized_block_proximal_gradient_method
          hproblem.toIsBlockProximalGradientProblem
          (hproblem.interior_effective_domain_point x0)
          sampled_block
          (k + 1)) ≥
      ((((1 : ℝ) / (2 * (Li (sampled_block k) : ℝ))) *
          ‖hproblem.toIsBlockProximalGradientProblem.gradient_mapping
              (Li (sampled_block k)) (sampled_block k)
              (randomized_block_proximal_gradient_method
                hproblem.toIsBlockProximalGradientProblem
                (hproblem.interior_effective_domain_point x0)
                sampled_block
                k)‖ ^
            (2 : ℕ) :
          ℝ) :
        EReal) := by
  let xk : effective_domain (separableSum g) :=
    ⟨randomized_block_proximal_gradient_method
        hproblem.toIsBlockProximalGradientProblem
        (hproblem.interior_effective_domain_point x0)
        sampled_block
        k,
      IsBlockProximalGradientProblem.randomized_block_proximal_gradient_iterate_mem_effective_domain
        hproblem.toIsBlockProximalGradientProblem
        x0
        sampled_block
        k⟩
  simpa [xk, randomized_block_proximal_gradient_method_succ] using
    IsBlockProximalGradientProblem.block_partial_gradient_sufficient_decrease_of_block_lipschitz
      hproblem.toIsBlockProximalGradientProblem
      (effective_domain_convex_of_is_convex_function hproblem.f_convex)
      (sampled_block k)
      (Li (sampled_block k))
      (fun x d hx hxd ↦ by
        simpa using
          hproblem.block_partial_gradient_lipschitz
            (sampled_block k)
            hx
            hxd)
      xk

end RandomizedBlockProximalGradientAssumptions

end

end

section

variable {ι : Type u} {Ei : ι → Type v}
variable [Fintype ι]
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [∀ i, ProperSpace (Ei i)]
variable {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
variable {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
variable {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
variable {Li : (i : ι) → PosReal}

/-- Coordinatewise packaging of the proximal-gradient residual for a randomized block method. -/
noncomputable abbrev randomized_block_gradient_mapping
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x : (i : ι) → Ei i) : (i : ι) → Ei i :=
  fun i ↦ h.gradient_mapping (Li i) i x

/-- The residual at block `i` is the block gradient mapping evaluated with
the positive block constant `Li i`. -/
@[simp] theorem randomized_block_gradient_mapping_apply
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x : (i : ι) → Ei i) (i : ι) :
    randomized_block_gradient_mapping h x i = h.gradient_mapping (Li i) i x := rfl

/-- The residual at block `i` is `Li i` times the difference between the
current block coordinate and its proximal-gradient point. -/
@[simp] theorem randomized_block_gradient_mapping_apply_def
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x : (i : ι) → Ei i) (i : ι) :
    randomized_block_gradient_mapping h x i =
      (Li i : ℝ) • (x i - h.prox_point (Li i) i x) := by
  exact h.gradient_mapping_def (Li i) x i

end

section

universe w

variable {Ω : Type w} [MeasurableSpace Ω]
variable {ι : Type u} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
variable {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [∀ i, ProperSpace (Ei i)]
variable {Li : ι → PosReal}
variable {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
variable {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
variable {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}

/-- The realized `n`-th RBPG iterate along the sample path `ω`, obtained by feeding the block
sequence `m ↦ sampled_block m ω` into the pathwise recursion. -/
noncomputable abbrev rbpg_pathwise_iterate
    (hproblem : RandomizedBlockProximalGradientAssumptions f g block_gradient XStar FOpt Li)
    (x0 : effective_domain (separableSum g))
    (sampled_block : ℕ → Ω → ι)
    (ω : Ω) (n : ℕ) : (i : ι) → Ei i :=
  randomized_block_proximal_gradient_method
    hproblem.toIsBlockProximalGradientProblem
    (hproblem.interior_effective_domain_point x0)
    (fun m ↦ sampled_block m ω)
    n

/-- Expanding `rbpg_pathwise_iterate` recovers the deterministic RBPG recursion driven by the
realized sample path `m ↦ sampled_block m ω`. -/
@[simp] theorem rbpg_pathwise_iterate_def
    (hproblem : RandomizedBlockProximalGradientAssumptions f g block_gradient XStar FOpt Li)
    (x0 : effective_domain (separableSum g))
    (sampled_block : ℕ → Ω → ι)
    (ω : Ω) (n : ℕ) :
    rbpg_pathwise_iterate hproblem x0 sampled_block ω n =
      randomized_block_proximal_gradient_method
        hproblem.toIsBlockProximalGradientProblem
        (hproblem.interior_effective_domain_point x0)
        (fun m ↦ sampled_block m ω)
        n :=
  rfl

/-- The iterate at time `n` depends only on the first `n` sampled
blocks. -/
lemma rbpgIterate_eq_of_prefix_eq
    (hproblem : RandomizedBlockProximalGradientAssumptions f g block_gradient XStar FOpt Li)
    (x0 : effective_domain (separableSum g))
    {σ τ : ℕ → ι} {n : ℕ}
    (hprefix : ∀ m < n, σ m = τ m) :
    randomized_block_proximal_gradient_method
        hproblem.toIsBlockProximalGradientProblem
        (hproblem.interior_effective_domain_point x0)
        σ
        n =
      randomized_block_proximal_gradient_method
        hproblem.toIsBlockProximalGradientProblem
        (hproblem.interior_effective_domain_point x0)
        τ
        n := by
  exact rbpgIterate_eq_of_core_prefix_eq hproblem.toIsBlockProximalGradientProblem
    (hproblem.interior_effective_domain_point x0) hprefix

end
