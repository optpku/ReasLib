/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Applications.TotalVariation
public import ReasLib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Optimization.PairDifferenceProximal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Proximal maps for split total variation

Each parity block of one-dimensional total variation penalizes differences
on disjoint adjacent pairs. The proximal objective therefore separates
into two-coordinate problems with an absolute-difference penalty and
scalar squared distances on any unpaired coordinates.

For each block the proximal set is a singleton. Its point applies the
two-coordinate shrinkage formula to each pair and leaves unpaired
coordinates at their input values.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

@[expose] public section

open scoped BigOperators
open EuclideanSpace
open WithLp (toLp)

noncomputable section

variable {n : ℕ}

-- Keep the summand private while exposing reduction of the proximal point to its correction sum.
set_option backward.privateInPublic true in
private def evenEdgeProxSummand (lam : PosReal) (x : EuclideanSpace ℝ (Fin n)) (i : Fin (n / 2)) : EuclideanSpace ℝ (Fin n) :=
  let e := one_dimensional_total_variation_even_edge i
  let l := one_dimensional_total_variation_edge_left e
  let r := one_dimensional_total_variation_edge_right e
  pair_difference_prox_correction lam
      (x l)
      (x r) •
    ((single l (1 : ℝ) : EuclideanSpace ℝ (Fin n)) - single r (1 : ℝ))

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- The explicit proximal point obtained by applying the two-coordinate correction independently to
all even-start pairs `(0,1), (2,3), ...` and leaving any last unpaired coordinate fixed. -/
def one_dimensional_total_variation_even_edge_prox_point (lam : PosReal) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x + ∑ i : Fin (n / 2), evenEdgeProxSummand lam x i

-- Proof sketch: unfold `one_dimensional_total_variation_even_edge_prox_point`; the right-hand side
-- is exactly
-- the sum of the pairwise corrections along the basis differences
-- `e_(2 i) - e_(2 i + 1)`.
/-- Expanding `one_dimensional_total_variation_even_edge_prox_point` gives the explicit sum of the
even-start pairwise shrinkage corrections. -/
@[simp] theorem one_dimensional_total_variation_even_edge_prox_point_eq (lam : PosReal) (x : EuclideanSpace ℝ (Fin n)) :
    one_dimensional_total_variation_even_edge_prox_point lam x =
      x +
        ∑ i : Fin (n / 2),
          let e := one_dimensional_total_variation_even_edge i
          let l := one_dimensional_total_variation_edge_left e
          let r := one_dimensional_total_variation_edge_right e
          pair_difference_prox_correction lam
              (x l)
              (x r) •
            ((single l (1 : ℝ) : EuclideanSpace ℝ (Fin n)) - single r (1 : ℝ)) :=
  rfl

/-- On `ℝ^(n+2)`, the even-edge penalty splits into the first
two-coordinate pair penalty and the even-edge penalty on the double tail. -/
theorem one_dimensional_total_variation_even_edge_penalty_eq_head_pair_add_tail
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    @one_dimensional_total_variation_even_edge_penalty (n + 2) lam x =
      pair_difference_penalty (lam : ℝ) (toLp 2 ![x 0, x 1]) +
        @one_dimensional_total_variation_even_edge_penalty (n) lam
          (toLp 2 (Fin.tail (Fin.tail x))) := by
  -- Reindex the even-starting edges into the head pair plus the shifted tail pairs.
  rw [one_dimensional_total_variation_even_edge_penalty_apply,
    one_dimensional_total_variation_even_edge_penalty_apply, pair_difference_penalty]
  have hhalf : (n + 2) / 2 = n / 2 + 1 := by
    omega
  let f : Fin (n / 2 + 1) → ℝ := fun i ↦
    |one_dimensional_total_variation_difference_operator (n + 2) x
        (@one_dimensional_total_variation_even_edge (n + 2) (Fin.cast hhalf.symm i))|
  have hsum_cast :
      ∑ i : Fin ((n + 2) / 2),
          |one_dimensional_total_variation_difference_operator (n + 2) x (@one_dimensional_total_variation_even_edge (n + 2) i)| =
        ∑ i : Fin (n / 2 + 1), f i := by
    exact Fintype.sum_equiv (finCongr hhalf)
      (fun i : Fin ((n + 2) / 2) ↦
        |one_dimensional_total_variation_difference_operator (n + 2) x (@one_dimensional_total_variation_even_edge (n + 2) i)|)
      f
      (fun i ↦ by simp [f])
  rw [hsum_cast, Fin.sum_univ_succ]
  have hhead : f 0 = |x 0 - x 1| := by
    simpa [f, hhalf, one_dimensional_total_variation_even_edge] using!
      congrArg abs
        (@one_dimensional_total_variation_difference_operator_apply_edge (n + 2) x
          (@one_dimensional_total_variation_even_edge (n + 2) (Fin.cast hhalf.symm 0)))
  have htail :
      ∑ i : Fin (n / 2), f i.succ =
        ∑ i : Fin (n / 2),
            |one_dimensional_total_variation_difference_operator n (toLp 2 (Fin.tail (Fin.tail x)))
                (@one_dimensional_total_variation_even_edge (n) i)| := by
    apply Finset.sum_congr rfl
    intro i hi
    have hterm :
        f i.succ =
          |one_dimensional_total_variation_difference_operator n (toLp 2 (Fin.tail (Fin.tail x)))
              (@one_dimensional_total_variation_even_edge (n) i)| := by
      have hleft :
          one_dimensional_total_variation_edge_left
              (one_dimensional_total_variation_even_edge
                (Fin.cast hhalf.symm i.succ)) =
            (one_dimensional_total_variation_edge_left
              (one_dimensional_total_variation_even_edge i)).succ.succ := by
        apply Fin.ext
        simp [one_dimensional_total_variation_even_edge]
        omega
      have hright :
          one_dimensional_total_variation_edge_right
              (one_dimensional_total_variation_even_edge
                (Fin.cast hhalf.symm i.succ)) =
            (one_dimensional_total_variation_edge_right
              (one_dimensional_total_variation_even_edge i)).succ.succ := by
        apply Fin.ext
        simp [one_dimensional_total_variation_even_edge]
        omega
      rw [show f i.succ =
          |one_dimensional_total_variation_difference_operator (n + 2) x
              (@one_dimensional_total_variation_even_edge (n + 2)
                (Fin.cast hhalf.symm i.succ))| by rfl]
      rw [one_dimensional_total_variation_difference_operator_apply_edge,
        one_dimensional_total_variation_difference_operator_apply_edge, hleft, hright]
      simp [Fin.tail]
    simpa using hterm
  rw [hhead, htail]
  simp [mul_add]

/-- The explicit proximal point is the canonical `prepend_pair`
reassembly of the head-pair proximal point and the recursive tail proximal point. -/
theorem one_dimensional_total_variation_even_edge_prox_point_eq_prepend_pair
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    one_dimensional_total_variation_even_edge_prox_point lam x =
      prepend_pair
        (pair_difference_prox_point (lam : ℝ) (x 0) (x 1))
        (one_dimensional_total_variation_even_edge_prox_point lam
          (toLp 2 (Fin.tail (Fin.tail x)))) := by
  change one_dimensional_total_variation_even_edge_prox_point lam x =
      toLp 2
        (Fin.cons ((pair_difference_prox_point (lam : ℝ) (x 0) (x 1)) 0)
          (Fin.cons ((pair_difference_prox_point (lam : ℝ) (x 0) (x 1)) 1)
            (one_dimensional_total_variation_even_edge_prox_point lam
              (toLp 2 (Fin.tail (Fin.tail x))))))
  -- Separate the first pair correction from the shifted tail corrections coordinatewise.
  have hhalf : (n + 2) / 2 = n / 2 + 1 := by
    omega
  let g : Fin (n / 2 + 1) → EuclideanSpace ℝ (Fin (n + 2)) := fun i ↦
    let e :=
      one_dimensional_total_variation_even_edge (Fin.cast hhalf.symm i)
    let l := one_dimensional_total_variation_edge_left e
    let r := one_dimensional_total_variation_edge_right e
    pair_difference_prox_correction lam
        (x l)
        (x r) •
      ((single l (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 2))) - single r (1 : ℝ))
  have hsum_cast :
      (∑ i : Fin ((n + 2) / 2),
          let e := one_dimensional_total_variation_even_edge i
          let l := one_dimensional_total_variation_edge_left e
          let r := one_dimensional_total_variation_edge_right e
          pair_difference_prox_correction lam
              (x l)
              (x r) •
            ((single l (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 2))) - single r (1 : ℝ))) =
        ∑ i : Fin (n / 2 + 1), g i := by
    exact Fintype.sum_equiv (finCongr hhalf)
      (fun i : Fin ((n + 2) / 2) ↦
        let e := one_dimensional_total_variation_even_edge i
        let l := one_dimensional_total_variation_edge_left e
        let r := one_dimensional_total_variation_edge_right e
        pair_difference_prox_correction lam
            (x l)
            (x r) •
          ((single l (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 2))) - single r (1 : ℝ)))
      g
      (fun i ↦ by simp [g])
  have hhead_left :
      one_dimensional_total_variation_edge_left
          (one_dimensional_total_variation_even_edge (Fin.cast hhalf.symm 0)) = 0 := by
    apply Fin.ext
    simp [one_dimensional_total_variation_even_edge]
  have hhead_right :
      one_dimensional_total_variation_edge_right
          (one_dimensional_total_variation_even_edge (Fin.cast hhalf.symm 0)) = 1 := by
    apply Fin.ext
    simp [one_dimensional_total_variation_even_edge]
  ext j
  refine Fin.cases ?_ ?_ j
  · rw [one_dimensional_total_variation_even_edge_prox_point_eq,
      one_dimensional_total_variation_even_edge_prox_point_eq, hsum_cast, Fin.sum_univ_succ]
    have htail_zero : ∑ i : Fin (n / 2), (g i.succ) 0 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hleft :
          one_dimensional_total_variation_edge_left
              (one_dimensional_total_variation_even_edge
                (Fin.cast hhalf.symm i.succ)) =
            (one_dimensional_total_variation_edge_left
              (one_dimensional_total_variation_even_edge i)).succ.succ := by
        apply Fin.ext
        simp [one_dimensional_total_variation_even_edge]
        omega
      have hright :
          one_dimensional_total_variation_edge_right
              (one_dimensional_total_variation_even_edge
                (Fin.cast hhalf.symm i.succ)) =
            (one_dimensional_total_variation_edge_right
              (one_dimensional_total_variation_even_edge i)).succ.succ := by
        apply Fin.ext
        simp [one_dimensional_total_variation_even_edge]
        omega
      simp [g, hleft, hright]
    have hhead_eq :
        x 0 + g 0 0 = (pair_difference_prox_point (lam : ℝ) (x 0) (x 1)) 0 := by
      dsimp only [g]
      rw [hhead_left, hhead_right]
      simp [pair_difference_prox_point]
    have hcoord :
        x 0 + (g 0 0 + ∑ i : Fin (n / 2), (g i.succ) 0) =
          (pair_difference_prox_point (lam : ℝ) (x 0) (x 1)) 0 := by
      rw [htail_zero]
      simpa [add_assoc] using hhead_eq
    simpa [Finset.sum_apply, add_assoc] using hcoord
  · intro j
    refine Fin.cases ?_ ?_ j
    · rw [one_dimensional_total_variation_even_edge_prox_point_eq,
        one_dimensional_total_variation_even_edge_prox_point_eq, hsum_cast, Fin.sum_univ_succ]
      have htail_zero : ∑ i : Fin (n / 2), (g i.succ) 1 = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hleft :
            one_dimensional_total_variation_edge_left
                (one_dimensional_total_variation_even_edge
                  (Fin.cast hhalf.symm i.succ)) =
              (one_dimensional_total_variation_edge_left
                (one_dimensional_total_variation_even_edge i)).succ.succ := by
          apply Fin.ext
          simp [one_dimensional_total_variation_even_edge]
          omega
        have hright :
            one_dimensional_total_variation_edge_right
                (one_dimensional_total_variation_even_edge
                  (Fin.cast hhalf.symm i.succ)) =
              (one_dimensional_total_variation_edge_right
                (one_dimensional_total_variation_even_edge i)).succ.succ := by
          apply Fin.ext
          simp [one_dimensional_total_variation_even_edge]
          omega
        have hone_ne_left :
            (1 : Fin (n + 2)) ≠
              (one_dimensional_total_variation_edge_left
                (one_dimensional_total_variation_even_edge i)).succ.succ := by
          simpa using
            (one_dimensional_total_variation_edge_left
              (one_dimensional_total_variation_even_edge i)).succ_succ_ne_one.symm
        have hone_ne_right :
            (1 : Fin (n + 2)) ≠
              (one_dimensional_total_variation_edge_right
                (one_dimensional_total_variation_even_edge i)).succ.succ := by
          simpa using
            (one_dimensional_total_variation_edge_right
              (one_dimensional_total_variation_even_edge i)).succ_succ_ne_one.symm
        simp [g, hleft, hright, hone_ne_left, hone_ne_right]
      have hhead_eq :
          x 1 + g 0 1 = (pair_difference_prox_point (lam : ℝ) (x 0) (x 1)) 1 := by
        dsimp only [g]
        rw [hhead_left, hhead_right]
        simp [sub_eq_add_neg, pair_difference_prox_point]
      have hcoord :
          x 1 + (g 0 1 + ∑ i : Fin (n / 2), (g i.succ) 1) =
            (pair_difference_prox_point (lam : ℝ) (x 0) (x 1)) 1 := by
        rw [htail_zero]
        simpa [add_assoc] using hhead_eq
      simpa [Finset.sum_apply, add_assoc] using hcoord
    · intro k
      rw [one_dimensional_total_variation_even_edge_prox_point_eq,
        one_dimensional_total_variation_even_edge_prox_point_eq, hsum_cast, Fin.sum_univ_succ]
      have hhead_zero : (g 0) k.succ.succ = 0 := by
        have hk_ne_zero : (k.succ.succ : Fin (n + 2)) ≠ 0 := by
          exact Fin.succ_ne_zero _
        have hk_ne_one : (k.succ.succ : Fin (n + 2)) ≠ 1 := by
          exact k.succ_succ_ne_one
        simp [g, hhead_left, hhead_right, hk_ne_zero, hk_ne_one]
      have htail_eq :
          ∑ i : Fin (n / 2), (g i.succ) k.succ.succ =
            ∑ i : Fin (n / 2),
              (let e := one_dimensional_total_variation_even_edge i
                let l := one_dimensional_total_variation_edge_left e
                let r := one_dimensional_total_variation_edge_right e
                pair_difference_prox_correction lam
                    ((toLp 2 (Fin.tail (Fin.tail x))) l)
                    ((toLp 2 (Fin.tail (Fin.tail x))) r) *
                  (((single l (1 : ℝ) : EuclideanSpace ℝ (Fin n)) - single r (1 : ℝ)) k)) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hleft :
            one_dimensional_total_variation_edge_left
                (one_dimensional_total_variation_even_edge
                  (Fin.cast hhalf.symm i.succ)) =
              (one_dimensional_total_variation_edge_left
                (one_dimensional_total_variation_even_edge i)).succ.succ := by
          apply Fin.ext
          simp [one_dimensional_total_variation_even_edge]
          omega
        have hright :
            one_dimensional_total_variation_edge_right
                (one_dimensional_total_variation_even_edge
                  (Fin.cast hhalf.symm i.succ)) =
              (one_dimensional_total_variation_edge_right
                (one_dimensional_total_variation_even_edge i)).succ.succ := by
          apply Fin.ext
          simp [one_dimensional_total_variation_even_edge]
          omega
        simp [g, hleft, hright, Fin.tail]
      have hcoord :
          x k.succ.succ + (g 0 k.succ.succ + ∑ i : Fin (n / 2), (g i.succ) k.succ.succ) =
            (one_dimensional_total_variation_even_edge_prox_point lam
              (toLp 2 (Fin.tail (Fin.tail x)))) k := by
        rw [hhead_zero]
        have htail_coord := congrArg (fun t : ℝ ↦ x k.succ.succ + t) htail_eq
        simpa [one_dimensional_total_variation_even_edge_prox_point_eq, Finset.sum_apply,
          Fin.tail, add_assoc, Pi.single_apply] using htail_coord
      simpa [Finset.sum_apply, add_assoc] using hcoord

/-- On `ℝ^(n+2)`, the proximal objective of the even-edge penalty
splits into the proximal objective of the first pair and the even-edge proximal objective on the
double tail. -/
theorem one_dimensional_total_variation_even_edge_proximal_objective_split
    (lam : PosReal) (x u : EuclideanSpace ℝ (Fin (n + 2))) :
    proximal_objective (@one_dimensional_total_variation_even_edge_penalty (n + 2) lam) x u =
      proximal_objective (pair_difference_penalty (lam : ℝ)) (toLp 2 ![x 0, x 1])
          (toLp 2 ![u 0, u 1]) +
        proximal_objective (@one_dimensional_total_variation_even_edge_penalty (n) lam)
          (toLp 2 (Fin.tail (Fin.tail x))) (toLp 2 (Fin.tail (Fin.tail u))) := by
  -- Rewrite the penalty and quadratic terms into the pair block plus the double-tail block.
  rw [proximal_objective_apply, proximal_objective_apply, proximal_objective_apply,
    one_dimensional_total_variation_even_edge_penalty_eq_head_pair_add_tail]
  have hpair :
      ‖(toLp 2 ![u 0, u 1]) - (toLp 2 ![x 0, x 1])‖ ^ (2 : ℕ) =
        (u 0 - x 0) ^ (2 : ℕ) + (u 1 - x 1) ^ (2 : ℕ) := by
    have hpair_norm :=
      EuclideanSpace.real_norm_sq_eq ((toLp 2 ![u 0, u 1]) - (toLp 2 ![x 0, x 1]))
    simpa [Fin.sum_univ_two, pow_two, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      hpair_norm
  have hnorm :
      ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal) =
        (((((1 / 2 : ℝ) * ‖(toLp 2 ![u 0, u 1]) - (toLp 2 ![x 0, x 1])‖ ^ (2 : ℕ)) : ℝ)) : EReal) +
          ((((1 / 2 : ℝ) *
              ‖(toLp 2 (Fin.tail (Fin.tail u))) - (toLp 2 (Fin.tail (Fin.tail x)))‖ ^ (2 : ℕ)) :
              ℝ) : EReal) := by
    exact_mod_cast (show
      (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) =
        (1 / 2 : ℝ) * ‖(toLp 2 ![u 0, u 1]) - (toLp 2 ![x 0, x 1])‖ ^ (2 : ℕ) +
          (1 / 2 : ℝ) *
            ‖(toLp 2 (Fin.tail (Fin.tail u))) - (toLp 2 (Fin.tail (Fin.tail x)))‖ ^ (2 : ℕ) by
      nlinarith [one_dimensional_total_variation_double_tail_norm_sq_split x u, hpair])
  rw [hnorm]
  simp [add_assoc, add_left_comm, add_comm]

/-- The recursive even-edge proximal objective is always finite, so
it can be cancelled as a real summand in `EReal` inequalities. -/
theorem one_dimensional_total_variation_even_edge_proximal_objective_eq_coe
    (lam : PosReal) (x u : EuclideanSpace ℝ (Fin n)) :
    ∃ r : ℝ,
      proximal_objective (one_dimensional_total_variation_even_edge_penalty lam) x u =
        (r : EReal) := by
  -- Unfold the even-edge penalty and the quadratic term; they are both coercions of real sums.
  refine ⟨(lam : ℝ) *
      ∑ i : Fin (n / 2), |one_dimensional_total_variation_difference_operator n u (one_dimensional_total_variation_even_edge i)| +
        (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ), ?_⟩
  simp [proximal_objective_apply, one_dimensional_total_variation_even_edge_penalty_apply,
    EReal.coe_add]

namespace OneDimTVEvenEdge
/-- On `ℝ^(n+2)`, proximal membership factorizes into the head pair
problem and the recursive double-tail problem. -/
theorem mem_prox_iff_head_pair_double_tail
    (lam : PosReal) (x u : EuclideanSpace ℝ (Fin (n + 2))) :
    u ∈ prox[@one_dimensional_total_variation_even_edge_penalty (n + 2) lam] x ↔
      toLp 2 ![u 0, u 1] ∈ prox[pair_difference_penalty (lam : ℝ)] (toLp 2 ![x 0, x 1]) ∧
        toLp 2 (Fin.tail (Fin.tail u)) ∈
          prox[@one_dimensional_total_variation_even_edge_penalty (n) lam]
            (toLp 2 (Fin.tail (Fin.tail x))) := by
  constructor
  · intro hu
    -- Freeze the head pair and vary only the tail block to read off recursive optimality.
    have htail_min :
        toLp 2 (Fin.tail (Fin.tail u)) ∈
          prox[@one_dimensional_total_variation_even_edge_penalty (n) lam]
            (toLp 2 (Fin.tail (Fin.tail x))) := by
      rw [mem_proximal_mapping_iff] at hu ⊢
      rw [isMinOn_univ_iff] at hu ⊢
      intro w
      let v : EuclideanSpace ℝ (Fin (n + 2)) := prepend_pair (toLp 2 ![u 0, u 1]) w
      have huv := hu v
      have hu_split :=
        @one_dimensional_total_variation_even_edge_proximal_objective_split (n) lam x u
      have hv_split :
          proximal_objective
              (@one_dimensional_total_variation_even_edge_penalty (n + 2) lam) x v =
            proximal_objective (pair_difference_penalty (lam : ℝ)) (toLp 2 ![x 0, x 1])
                (toLp 2 ![u 0, u 1]) +
              proximal_objective
                (@one_dimensional_total_variation_even_edge_penalty (n) lam)
                (toLp 2 (Fin.tail (Fin.tail x))) w := by
        simpa only [v, prepend_pair_head_pair, prepend_pair_double_tail] using
          (one_dimensional_total_variation_even_edge_proximal_objective_split lam x v)
      rw [hu_split, hv_split] at huv
      obtain ⟨r, hr⟩ :=
        pair_difference_proximal_objective_eq_coe
          (lam : ℝ) (toLp 2 ![x 0, x 1]) (toLp 2 ![u 0, u 1])
      rw [hr] at huv
      exact ((EReal.addLECancellable_coe r).add_le_add_iff_left).mp huv
    -- Freeze the tail block and vary only the head pair to read off the pairwise proximality.
    have hhead_min :
        toLp 2 ![u 0, u 1] ∈ prox[pair_difference_penalty (lam : ℝ)] (toLp 2 ![x 0, x 1]) := by
      rw [mem_proximal_mapping_iff] at hu ⊢
      rw [isMinOn_univ_iff] at hu ⊢
      intro p
      let v : EuclideanSpace ℝ (Fin (n + 2)) :=
        prepend_pair p (toLp 2 (Fin.tail (Fin.tail u)))
      have huv := hu v
      have hu_split :=
        @one_dimensional_total_variation_even_edge_proximal_objective_split (n) lam x u
      have hv_split :
          proximal_objective
              (@one_dimensional_total_variation_even_edge_penalty (n + 2) lam) x v =
            proximal_objective (pair_difference_penalty (lam : ℝ)) (toLp 2 ![x 0, x 1]) p +
              proximal_objective
                (@one_dimensional_total_variation_even_edge_penalty (n) lam)
                (toLp 2 (Fin.tail (Fin.tail x))) (toLp 2 (Fin.tail (Fin.tail u))) := by
        simpa only [v, prepend_pair_head_pair, prepend_pair_double_tail] using
          (one_dimensional_total_variation_even_edge_proximal_objective_split lam x v)
      rw [hu_split, hv_split] at huv
      obtain ⟨r, hr⟩ :=
        @one_dimensional_total_variation_even_edge_proximal_objective_eq_coe
          (n) lam (toLp 2 (Fin.tail (Fin.tail x))) (toLp 2 (Fin.tail (Fin.tail u)))
      rw [hr] at huv
      exact ((EReal.addLECancellable_coe r).add_le_add_iff_right).mp huv
    exact ⟨hhead_min, htail_min⟩
  · rintro ⟨hhead_min, htail_min⟩
    rw [mem_proximal_mapping_iff]
    rw [isMinOn_univ_iff]
    intro v
    -- Once both blocks are separately minimal, add the two block inequalities after splitting.
    have hsplit_u :=
      @one_dimensional_total_variation_even_edge_proximal_objective_split (n) lam x u
    have hsplit_v :=
      @one_dimensional_total_variation_even_edge_proximal_objective_split (n) lam x v
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hhead_min htail_min
    rw [hsplit_u, hsplit_v]
    have hhead_le := hhead_min (toLp 2 ![v 0, v 1])
    have htail_le := htail_min (toLp 2 (Fin.tail (Fin.tail v)))
    exact add_le_add hhead_le htail_le
end OneDimTVEvenEdge

-- Proof sketch: use the separability of `one_dimensional_total_variation_even_edge_penalty lam`
-- across the
-- disjoint even-start pairs, apply the two-coordinate proximal formula on each
-- block, and reassemble the unique minimizer as the sum of the independent pairwise corrections.
/-- For the first split total-variation block
`g₁(x) = λ ∑ |x_(2 i) - x_(2 i + 1)|`, realized on `Fin n` as the even-start adjacent pairs
`(0,1), (2,3), ...`, the proximal mapping is the singleton containing the point obtained by the
explicit pairwise correction formula on each such pair, for the positive weight
`lam : PosReal`. -/
theorem prox_one_dimensional_total_variation_even_edge_penalty_eq_singleton
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin n)) :
    prox[one_dimensional_total_variation_even_edge_penalty lam] x =
      {one_dimensional_total_variation_even_edge_prox_point lam x} := by
  -- Prove the singleton formula by peeling off one disjoint pair at a time.
  induction n using Nat.twoStepInduction with
  | zero =>
      have hpen0 :
          @one_dimensional_total_variation_even_edge_penalty (0) lam =
            (0 : EuclideanSpace ℝ (Fin 0) → EReal) := by
        funext u
        simp [one_dimensional_total_variation_even_edge_penalty_apply]
      calc
        prox[@one_dimensional_total_variation_even_edge_penalty (0) lam] x = {x} := by
          rw [hpen0]
          simpa using prox_zero_eq_singleton x
        _ = {@one_dimensional_total_variation_even_edge_prox_point (0) lam x} := by
          congr 1
          simp [one_dimensional_total_variation_even_edge_prox_point_eq]
  | one =>
      have hpen1 :
          @one_dimensional_total_variation_even_edge_penalty (1) lam =
            (0 : EuclideanSpace ℝ (Fin 1) → EReal) := by
        funext u
        simp [one_dimensional_total_variation_even_edge_penalty_apply]
      calc
        prox[@one_dimensional_total_variation_even_edge_penalty (1) lam] x = {x} := by
          rw [hpen1]
          simpa using prox_zero_eq_singleton x
        _ = {@one_dimensional_total_variation_even_edge_prox_point (1) lam x} := by
          congr 1
          simp [one_dimensional_total_variation_even_edge_prox_point_eq]
  | more n ih =>
      ext u
      constructor
      · intro hu
        rw [Set.mem_singleton_iff]
        have hu_factor :
            toLp 2 ![u 0, u 1] ∈ prox[pair_difference_penalty (lam : ℝ)] (toLp 2 ![x 0, x 1]) ∧
              toLp 2 (Fin.tail (Fin.tail u)) ∈
                prox[@one_dimensional_total_variation_even_edge_penalty (n) lam]
                  (toLp 2 (Fin.tail (Fin.tail x))) := by
          exact
            (@OneDimTVEvenEdge.mem_prox_iff_head_pair_double_tail
              (n) lam x u).1 hu
        rcases hu_factor with ⟨hhead_min, htail_min⟩
        have hhead_eq :
            toLp 2 ![u 0, u 1] = pair_difference_prox_point (lam : ℝ) (x 0) (x 1) := by
          rw [prox_pair_difference_penalty_eq_singleton (lam : ℝ) lam.2.le (x 0) (x 1)] at hhead_min
          simpa using hhead_min
        have htail_eq :
            toLp 2 (Fin.tail (Fin.tail u)) =
              @one_dimensional_total_variation_even_edge_prox_point (n) lam
                (toLp 2 (Fin.tail (Fin.tail x))) := by
          rw [ih (toLp 2 (Fin.tail (Fin.tail x)))] at htail_min
          simpa using htail_min
        calc
          u =
              prepend_pair
                (pair_difference_prox_point (lam : ℝ) (x 0) (x 1))
                (@one_dimensional_total_variation_even_edge_prox_point (n) lam
                  (toLp 2 (Fin.tail (Fin.tail x)))) := by
            rw [← prepend_pair_reconstruct u]
            rw [hhead_eq, htail_eq]
          _ = @one_dimensional_total_variation_even_edge_prox_point (n + 2) lam x := by
            symm
            exact
              @one_dimensional_total_variation_even_edge_prox_point_eq_prepend_pair
                (n) lam x
      · intro hu
        rw [Set.mem_singleton_iff] at hu
        subst hu
        apply
          (@OneDimTVEvenEdge.mem_prox_iff_head_pair_double_tail
            (n) lam x
            (@one_dimensional_total_variation_even_edge_prox_point (n + 2) lam x)).2
        have hhead_min :
            toLp 2
                ![(@one_dimensional_total_variation_even_edge_prox_point (n + 2) lam x) 0,
                  (@one_dimensional_total_variation_even_edge_prox_point (n + 2) lam x) 1] ∈
              prox[pair_difference_penalty (lam : ℝ)] (toLp 2 ![x 0, x 1]) := by
          rw [@one_dimensional_total_variation_even_edge_prox_point_eq_prepend_pair (n) lam x]
          rw [prox_pair_difference_penalty_eq_singleton (lam : ℝ) lam.2.le (x 0) (x 1)]
          ext i
          fin_cases i <;> simp [pair_difference_prox_point]
        have htail_min :
            toLp 2
                (Fin.tail
                  (Fin.tail
                    (@one_dimensional_total_variation_even_edge_prox_point (n + 2) lam x))) ∈
              prox[@one_dimensional_total_variation_even_edge_penalty (n) lam]
                (toLp 2 (Fin.tail (Fin.tail x))) := by
          rw [@one_dimensional_total_variation_even_edge_prox_point_eq_prepend_pair (n) lam x]
          rw [ih (toLp 2 (Fin.tail (Fin.tail x)))]
          simp
        exact ⟨hhead_min, htail_min⟩

-- Let the exposed proximal point reduce through this private summand.
set_option backward.privateInPublic true in
private def oddEdgeProxSummand (lam : PosReal) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin ((n - 1) / 2)) : EuclideanSpace ℝ (Fin n) :=
  let e := one_dimensional_total_variation_odd_edge i
  let l := one_dimensional_total_variation_edge_left e
  let r := one_dimensional_total_variation_edge_right e
  pair_difference_prox_correction lam
      (x l)
      (x r) •
    ((single l (1 : ℝ) : EuclideanSpace ℝ (Fin n)) - single r (1 : ℝ))

-- Expose reduction to the correction sum while keeping the summand private.
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- For a positive weight, the odd-edge proximal point applies two-coordinate shrinkage independently
to `(1,2), (3,4), ...` and fixes all untouched coordinates. -/
def one_dimensional_total_variation_odd_edge_prox_point
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x + ∑ i : Fin ((n - 1) / 2), oddEdgeProxSummand lam x i

-- Proof sketch: unfold `one_dimensional_total_variation_odd_edge_prox_point`; the right-hand side
-- is the sum of the pairwise corrections along the basis differences
-- `e_(2 i + 1) - e_(2 i + 2)`.
/-- Expanding `one_dimensional_total_variation_odd_edge_prox_point` gives the explicit sum of the
odd-start pairwise shrinkage corrections. -/
@[simp] theorem one_dimensional_total_variation_odd_edge_prox_point_eq
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin n)) :
    one_dimensional_total_variation_odd_edge_prox_point lam x =
      x +
        ∑ i : Fin ((n - 1) / 2),
          let e := one_dimensional_total_variation_odd_edge i
          let l := one_dimensional_total_variation_edge_left e
          let r := one_dimensional_total_variation_edge_right e
          pair_difference_prox_correction lam
              (x l)
              (x r) •
            ((single l (1 : ℝ) : EuclideanSpace ℝ (Fin n)) - single r (1 : ℝ)) :=
  rfl

/-- On `ℝ^(n+1)`, the odd-edge proximal point keeps the first
coordinate and applies the even-edge proximal point to the tail coordinates. -/
theorem odd_edge_prox_point_eq_cons_even_edge_prox_point
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    one_dimensional_total_variation_odd_edge_prox_point lam x =
      toLp 2
        (Fin.cons (x 0)
          (one_dimensional_total_variation_even_edge_prox_point lam
            (toLp 2 (Fin.tail x)))) := by
  -- Compare coordinates: the odd-edge correction never touches index `0`, and on the tail it is
  -- the even-edge correction after shifting the indices.
  ext j
  refine Fin.cases ?_ ?_ j
  · rw [one_dimensional_total_variation_odd_edge_prox_point_eq]
    simp only [Fin.cons_zero]
    have hsum :
        ∑ i : Fin ((n + 1 - 1) / 2),
            (let e := one_dimensional_total_variation_odd_edge i
             let l := one_dimensional_total_variation_edge_left e
             let r := one_dimensional_total_variation_edge_right e
             pair_difference_prox_correction lam (x l) (x r) •
               ((single l (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1))) - single r (1 : ℝ))) 0 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hleft_ne :
          one_dimensional_total_variation_edge_left
              (one_dimensional_total_variation_odd_edge i) ≠ 0 := by
        intro h
        have hval := congrArg Fin.val h
        simp [one_dimensional_total_variation_odd_edge] at hval
      have hright_ne :
          one_dimensional_total_variation_edge_right
              (one_dimensional_total_variation_odd_edge i) ≠ 0 := by
        intro h
        have hval := congrArg Fin.val h
        simp [one_dimensional_total_variation_odd_edge] at hval
      simp [hleft_ne, hright_ne]
    simpa using! hsum
  · intro j
    rw [one_dimensional_total_variation_odd_edge_prox_point_eq,
      one_dimensional_total_variation_even_edge_prox_point_eq]
    simp [Fin.cons, Fin.tail]
    congr 2
    funext i
    have hleft :
        one_dimensional_total_variation_edge_left
            (one_dimensional_total_variation_odd_edge i) =
          (one_dimensional_total_variation_edge_left
            (one_dimensional_total_variation_even_edge i)).succ := by
      apply Fin.ext
      simp [one_dimensional_total_variation_odd_edge, one_dimensional_total_variation_even_edge]
    have hright :
        one_dimensional_total_variation_edge_right
            (one_dimensional_total_variation_odd_edge i) =
          (one_dimensional_total_variation_edge_right
            (one_dimensional_total_variation_even_edge i)).succ := by
      apply Fin.ext
      simp [one_dimensional_total_variation_odd_edge, one_dimensional_total_variation_even_edge]
    rw [hleft, hright]
    congr 1
    simp [Pi.single_apply]

/-- The odd-edge proximal point fixes the head coordinate. -/
@[simp] theorem one_dimensional_total_variation_odd_edge_prox_point_zero
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    one_dimensional_total_variation_odd_edge_prox_point lam x 0 = x 0 := by
  -- Read the head coordinate from the explicit `Fin.cons` decomposition.
  rw [odd_edge_prox_point_eq_cons_even_edge_prox_point lam x]
  simp

/-- The tail of the odd-edge proximal point is the
even-edge proximal point of the tail data. -/
@[simp] theorem one_dimensional_total_variation_tail_odd_edge_prox_point
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    toLp 2 (Fin.tail (one_dimensional_total_variation_odd_edge_prox_point lam x)) =
      one_dimensional_total_variation_even_edge_prox_point lam (toLp 2 (Fin.tail x)) := by
  -- Apply `Fin.tail` to the `Fin.cons` decomposition to remove the untouched head coordinate.
  simpa using congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ toLp 2 (Fin.tail y))
    (odd_edge_prox_point_eq_cons_even_edge_prox_point lam x)

/-- In `ℝ^(n+1)`, the proximal objective of the odd-edge penalty
splits into the even-edge proximal objective on the tail plus the scalar quadratic term for the
first coordinate. -/
theorem one_dimensional_total_variation_odd_edge_proximal_objective_split
    (lam : PosReal) (x u : EuclideanSpace ℝ (Fin (n + 1))) :
    proximal_objective (one_dimensional_total_variation_odd_edge_penalty lam) x u =
      proximal_objective (one_dimensional_total_variation_even_edge_penalty lam)
          (toLp 2 (Fin.tail x)) (toLp 2 (Fin.tail u)) +
        ((((1 / 2 : ℝ) * (u 0 - x 0) ^ (2 : ℕ)) : ℝ) : EReal) := by
  -- Rewrite the odd penalty through the tail and split the quadratic term coordinatewise.
  rw [proximal_objective_apply, proximal_objective_apply,
    odd_edge_penalty_eq_even_edge_penalty_tail]
  have hnorm :
      ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal) =
        ((((1 / 2 : ℝ) * ‖(toLp 2 (Fin.tail u)) - (toLp 2 (Fin.tail x))‖ ^ (2 : ℕ)) : ℝ) :
          EReal) +
          ((((1 / 2 : ℝ) * (u 0 - x 0) ^ (2 : ℕ)) : ℝ) : EReal) := by
    exact_mod_cast (show
      (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) =
        (1 / 2 : ℝ) * ‖(toLp 2 (Fin.tail u)) - (toLp 2 (Fin.tail x))‖ ^ (2 : ℕ) +
          (1 / 2 : ℝ) * (u 0 - x 0) ^ (2 : ℕ) by
      nlinarith [EuclideanSpace.norm_sub_sq_eq_head_add_tail x u])
  rw [hnorm]
  simp [add_assoc]

/-- At a candidate formed by prepending a scalar to a tail vector, the odd-edge proximal
objective is the even-edge tail objective plus half the squared head-coordinate difference. -/
theorem one_dimensional_total_variation_odd_edge_proximal_objective_cons
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    proximal_objective (one_dimensional_total_variation_odd_edge_penalty lam) x
        (toLp 2 (Fin.cons a z)) =
      proximal_objective (one_dimensional_total_variation_even_edge_penalty lam)
          (toLp 2 (Fin.tail x)) z +
        ((((1 / 2 : ℝ) * (a - x 0) ^ (2 : ℕ)) : ℝ) : EReal) := by
  -- Specialize the tail-splitting identity to the explicit `head :: tail` reconstruction.
  simpa using
    (one_dimensional_total_variation_odd_edge_proximal_objective_split lam x (toLp 2 (Fin.cons a z)))

/-- Resetting the candidate head coordinate to `x 0` removes the scalar
quadratic term from the odd-edge objective split. -/
@[simp] theorem one_dimensional_total_variation_odd_edge_proximal_objective_cons_head
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin (n + 1))) (z : EuclideanSpace ℝ (Fin n)) :
    proximal_objective (one_dimensional_total_variation_odd_edge_penalty lam) x
        (toLp 2 (Fin.cons (x 0) z)) =
      proximal_objective (one_dimensional_total_variation_even_edge_penalty lam)
          (toLp 2 (Fin.tail x)) z := by
  -- The added scalar correction vanishes because the reconstructed vector keeps the original head.
  rw [one_dimensional_total_variation_odd_edge_proximal_objective_cons]
  simp

/-- A vector belongs to the odd-edge proximal set exactly when its head equals the input head
and its tail belongs to the even-edge proximal set of the input tail. -/
theorem mem_prox_odd_edge_penalty_iff_head_eq_tail_mem
    (lam : PosReal) (x u : EuclideanSpace ℝ (Fin (n + 1))) :
    u ∈ prox[one_dimensional_total_variation_odd_edge_penalty lam] x ↔
      u 0 = x 0 ∧
        toLp 2 (Fin.tail u) ∈
          prox[one_dimensional_total_variation_even_edge_penalty lam]
            (toLp 2 (Fin.tail x)) := by
  constructor
  · intro hu
    have htail_min :
        toLp 2 (Fin.tail u) ∈
          prox[one_dimensional_total_variation_even_edge_penalty lam]
            (toLp 2 (Fin.tail x)) := by
      -- Freeze the head coordinate at `x 0` and compare only the tail competitors.
      rw [mem_proximal_mapping_iff] at hu ⊢
      rw [isMinOn_univ_iff] at hu ⊢
      intro z
      let v : EuclideanSpace ℝ (Fin (n + 1)) := toLp 2 (Fin.cons (x 0) z)
      have huv := hu v
      have hu_split :=
        one_dimensional_total_variation_odd_edge_proximal_objective_split lam x u
      have hv_split :
          proximal_objective
              (one_dimensional_total_variation_odd_edge_penalty lam) x v =
            proximal_objective
                (one_dimensional_total_variation_even_edge_penalty lam)
                (toLp 2 (Fin.tail x)) z := by
        simpa [v] using
          (one_dimensional_total_variation_odd_edge_proximal_objective_cons_head lam x z)
      have hhead_nonneg :
          (0 : EReal) ≤ ((((1 / 2 : ℝ) * (u 0 - x 0) ^ (2 : ℕ)) : ℝ) : EReal) := by
        positivity
      rw [hu_split, hv_split] at huv
      have hdrop :
          proximal_objective (one_dimensional_total_variation_even_edge_penalty lam)
              (toLp 2 (Fin.tail x)) (toLp 2 (Fin.tail u)) ≤
            proximal_objective (one_dimensional_total_variation_even_edge_penalty lam)
              (toLp 2 (Fin.tail x)) (toLp 2 (Fin.tail u)) +
                ((((1 / 2 : ℝ) * (u 0 - x 0) ^ (2 : ℕ)) : ℝ) : EReal) := by
        simpa using le_add_of_nonneg_right hhead_nonneg
      exact le_trans hdrop huv
    have hhead : u 0 = x 0 := by
      -- Reset only the head coordinate; minimality forces the extra scalar term to vanish.
      let v : EuclideanSpace ℝ (Fin (n + 1)) := toLp 2 (Fin.cons (x 0) (Fin.tail u))
      have huv :
          proximal_objective
              (one_dimensional_total_variation_odd_edge_penalty lam) x u ≤
            proximal_objective
              (one_dimensional_total_variation_odd_edge_penalty lam) x v := by
        rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hu
        exact hu v
      have hu_split :=
        one_dimensional_total_variation_odd_edge_proximal_objective_split lam x u
      have hv_split :
          proximal_objective
              (one_dimensional_total_variation_odd_edge_penalty lam) x v =
            proximal_objective
                (one_dimensional_total_variation_even_edge_penalty lam)
                (toLp 2 (Fin.tail x)) (toLp 2 (Fin.tail u)) := by
        simpa [v] using
          (one_dimensional_total_variation_odd_edge_proximal_objective_cons_head lam x (toLp 2 (Fin.tail u)))
      rw [hu_split, hv_split] at huv
      have hnonneg :
          (0 : EReal) ≤ ((((1 / 2 : ℝ) * (u 0 - x 0) ^ (2 : ℕ)) : ℝ) : EReal) := by
        positivity
      obtain ⟨r, hr⟩ :=
        one_dimensional_total_variation_even_edge_proximal_objective_eq_coe lam (toLp 2 (Fin.tail x)) (toLp 2 (Fin.tail u))
      have hsum_le : r + (1 / 2 : ℝ) * (u 0 - x 0) ^ (2 : ℕ) ≤ r := by
        rw [hr] at huv
        exact_mod_cast huv
      have hle_zero :
          ((((1 / 2 : ℝ) * (u 0 - x 0) ^ (2 : ℕ)) : ℝ) : EReal) ≤ 0 := by
        have hle_zero_real : (1 / 2 : ℝ) * (u 0 - x 0) ^ (2 : ℕ) ≤ 0 := by
          linarith
        exact_mod_cast hle_zero_real
      have hzero :
          ((((1 / 2 : ℝ) * (u 0 - x 0) ^ (2 : ℕ)) : ℝ) : EReal) = 0 :=
        le_antisymm hle_zero hnonneg
      have hzero_real : (1 / 2 : ℝ) * (u 0 - x 0) ^ (2 : ℕ) = 0 := by
        exact_mod_cast hzero
      have hsq : (u 0 - x 0) ^ (2 : ℕ) = 0 := by
        linarith
      have hsub : u 0 - x 0 = 0 := by
        exact eq_zero_of_pow_eq_zero hsq
      linarith
    exact ⟨hhead, htail_min⟩
  · rintro ⟨hhead, htail_min⟩
    rw [mem_proximal_mapping_iff]
    rw [isMinOn_univ_iff]
    intro v
    -- Compare the split odd objective against the minimized tail objective and the nonnegative
    -- scalar head correction.
    have hsplit_u :=
      one_dimensional_total_variation_odd_edge_proximal_objective_split lam x u
    have hsplit_v :=
      one_dimensional_total_variation_odd_edge_proximal_objective_split lam x v
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at htail_min
    rw [hsplit_u, hsplit_v]
    have htail_le := htail_min (toLp 2 (Fin.tail v))
    have hhead_zero :
        ((((1 / 2 : ℝ) * (u 0 - x 0) ^ (2 : ℕ)) : ℝ) : EReal) = 0 := by
      simp [hhead]
    have hhead_nonneg :
        (0 : EReal) ≤ ((((1 / 2 : ℝ) * (v 0 - x 0) ^ (2 : ℕ)) : ℝ) : EReal) := by
      positivity
    have htail_le' :
        proximal_objective (one_dimensional_total_variation_even_edge_penalty lam)
            (toLp 2 (Fin.tail x)) (toLp 2 (Fin.tail u)) +
            ((((1 / 2 : ℝ) * (u 0 - x 0) ^ (2 : ℕ)) : ℝ) : EReal) ≤
          proximal_objective (one_dimensional_total_variation_even_edge_penalty lam)
            (toLp 2 (Fin.tail x)) (toLp 2 (Fin.tail v)) := by
      rw [hhead_zero]
      simpa using htail_le
    calc
      proximal_objective (one_dimensional_total_variation_even_edge_penalty lam)
          (toLp 2 (Fin.tail x)) (toLp 2 (Fin.tail u)) +
          ((((1 / 2 : ℝ) * (u 0 - x 0) ^ (2 : ℕ)) : ℝ) : EReal)
          ≤
        proximal_objective (one_dimensional_total_variation_even_edge_penalty lam)
          (toLp 2 (Fin.tail x)) (toLp 2 (Fin.tail v)) := htail_le'
      _ ≤
        proximal_objective (one_dimensional_total_variation_even_edge_penalty lam)
          (toLp 2 (Fin.tail x)) (toLp 2 (Fin.tail v)) +
          ((((1 / 2 : ℝ) * (v 0 - x 0) ^ (2 : ℕ)) : ℝ) : EReal) :=
            le_add_of_nonneg_right hhead_nonneg

/-- For every finite dimension and positive weight, the proximal map of the odd-start
total-variation penalty is the singleton given by independent two-coordinate shrinkage on the
odd-start adjacent pairs, with all remaining coordinates fixed. -/
theorem prox_one_dimensional_total_variation_odd_edge_penalty_eq_singleton
    (lam : PosReal) (x : EuclideanSpace ℝ (Fin n)) :
    prox[one_dimensional_total_variation_odd_edge_penalty lam] x =
      {one_dimensional_total_variation_odd_edge_prox_point lam x} := by
  cases n with
  | zero =>
      -- With no coordinates, the odd-edge penalty is identically zero and the proximal map fixes
      -- the unique point.
      have hpen0 :
          one_dimensional_total_variation_odd_edge_penalty lam =
            (0 : EuclideanSpace ℝ (Fin 0) → EReal) := by
        funext u
        simp [one_dimensional_total_variation_odd_edge_penalty_apply]
      calc
        prox[one_dimensional_total_variation_odd_edge_penalty lam] x = {x} := by
          rw [hpen0]
          simpa using prox_zero_eq_singleton x
        _ = {one_dimensional_total_variation_odd_edge_prox_point lam x} := by
          congr 1
          simp [one_dimensional_total_variation_odd_edge_prox_point_eq]
  | succ n =>
      -- Reduce the odd-edge problem on `ℝ^(n+1)` to the even-edge problem on the tail.
      ext u
      constructor
      · intro hu
        rw [Set.mem_singleton_iff]
        have hu_factor :
            u 0 = x 0 ∧
            toLp 2 (Fin.tail u) ∈
              prox[one_dimensional_total_variation_even_edge_penalty lam]
                (toLp 2 (Fin.tail x)) := by
          exact
            (mem_prox_odd_edge_penalty_iff_head_eq_tail_mem lam x u).1 hu
        rcases hu_factor with ⟨hhead, htail_min⟩
        have htail_eq :
            toLp 2 (Fin.tail u) =
              one_dimensional_total_variation_even_edge_prox_point lam
                (toLp 2 (Fin.tail x)) := by
          rw [prox_one_dimensional_total_variation_even_edge_penalty_eq_singleton lam (toLp 2 (Fin.tail x))] at htail_min
          simpa using htail_min
        calc
          u =
              toLp 2
                (Fin.cons (x 0)
                  (one_dimensional_total_variation_even_edge_prox_point lam
                    (toLp 2 (Fin.tail x)))) := by
            ext j
            refine Fin.cases ?_ ?_ j
            · simpa using hhead
            · intro j
              simpa [hhead] using! congrArg (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) htail_eq
          _ = one_dimensional_total_variation_odd_edge_prox_point lam x := by
            symm
            exact odd_edge_prox_point_eq_cons_even_edge_prox_point lam x
      · intro hu
        rw [Set.mem_singleton_iff] at hu
        subst hu
        apply
          (mem_prox_odd_edge_penalty_iff_head_eq_tail_mem lam x
            (one_dimensional_total_variation_odd_edge_prox_point lam x)).2
        have htail_min :
            toLp 2
                (Fin.tail
                  (one_dimensional_total_variation_odd_edge_prox_point lam x)) ∈
              prox[one_dimensional_total_variation_even_edge_penalty lam]
                (toLp 2 (Fin.tail x)) := by
          rw [one_dimensional_total_variation_tail_odd_edge_prox_point lam x]
          rw [prox_one_dimensional_total_variation_even_edge_penalty_eq_singleton lam (toLp 2 (Fin.tail x))]
          simp
        have hhead :
            one_dimensional_total_variation_odd_edge_prox_point lam x 0 = x 0 := by
          -- The decomposition theorem already records that the head coordinate is unchanged.
          simpa using one_dimensional_total_variation_odd_edge_prox_point_zero lam x
        exact ⟨hhead, htail_min⟩
