module

public import ReasLib.Optimization.Applications.TotalVariation
public import ReasLib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Optimization.PairDifferenceProximal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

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
