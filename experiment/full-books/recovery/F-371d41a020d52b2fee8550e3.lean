import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_371d41a020d52b2fee8550e3

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name







-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open InnerProductSpace (toDualMap)
open scoped BigOperators Pointwise
open WithLp (ofLp)

section

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/- Example 6.50 is `source-facing`: the textbook object is the sum of the `k` largest coordinates
of a vector in `ℝ^n`, and the prox formula is stated through the projection onto the capped-simplex
set `C = {y | eᵀ y = k, 0 ≤ y ≤ e}`. Domain sampling against the Chapter 1 owners
`coordinateHyperplane` and `Box[ℓ,u]`, and the Chapter 6 owners `support_function`, `prox[...]`,
and `metricProjection`, shows that the primitive data here are:

- the source-facing capped-simplex owner set itself,
- the function `sum_of_k_largest_values`.

The hyperplane/box realization is only a `bridge/view` to the upstream canonical constraint-set
API, so the public theorem surface should be centered on the named capped-simplex owner rather
than on a repeated raw preimage expression. -/

variable (ι)

/-  The capped-simplex constraint set from Example 6.50:
`{y | ∑ i, y i = k, 0 ≤ y i ≤ 1}`. -/

def recovered_0 (k : ℕ) : Set E :=
  {y | (∑ i, y i) = k ∧ ∀ i : ι, 0 ≤ y i ∧ y i ≤ 1}

/-  A vector belongs to the capped simplex exactly when its coordinates sum to `k` and each
coordinate lies in the interval `[0, 1]`. -/

example : @recovered_0 = @_root_.sum_of_k_largest_constraint_set := rfl
#print axioms recovered_0
abbrev sum_of_k_largest_constraint_set := @recovered_0

@[simp] theorem recovered_1 {k : ℕ} {y : E} :
    y ∈ sum_of_k_largest_constraint_set ι k ↔
      (∑ i, y i) = k ∧ ∀ i : ι, 0 ≤ y i ∧ y i ≤ 1 := by
  first
  | exact _root_.mem_sum_of_k_largest_constraint_set_iff
  | exact _root_.mem_sum_of_k_largest_constraint_set_iff (k := k) (y := y)
  | solve | apply _root_.mem_sum_of_k_largest_constraint_set_iff <;> assumption

#print axioms recovered_1
abbrev mem_sum_of_k_largest_constraint_set_iff := @recovered_1

theorem recovered_2 (k : ℕ) :
    sum_of_k_largest_constraint_set ι k =
      (ofLp ⁻¹'
        (coordinateHyperplane (1 : ι → ℝ) k ∩
          Box[(0 : ι → EReal), (1 : ι → EReal)]) : Set E) := by
  first
  | exact _root_.sum_of_k_largest_constraint_set_eq_preimage
  | exact _root_.sum_of_k_largest_constraint_set_eq_preimage (k := k)
  | solve | apply _root_.sum_of_k_largest_constraint_set_eq_preimage <;> assumption

#print axioms recovered_2
abbrev sum_of_k_largest_constraint_set_eq_preimage_coordinateHyperplane_inter_box := @recovered_2

theorem recovered_3 {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (sum_of_k_largest_constraint_set ι k).Nonempty := by
  first
  | exact _root_.sum_of_k_largest_constraint_set_nonempty
  | exact _root_.sum_of_k_largest_constraint_set_nonempty (k := k) (hk := hk)
  | solve | apply _root_.sum_of_k_largest_constraint_set_nonempty <;> assumption

#print axioms recovered_3
abbrev sum_of_k_largest_constraint_set_nonempty := @recovered_3

theorem recovered_4 (k : ℕ) :
    IsClosed (sum_of_k_largest_constraint_set ι k) := by
  first
  | exact _root_.sum_of_k_largest_constraint_set_closed
  | exact _root_.sum_of_k_largest_constraint_set_closed (k := k)
  | solve | apply _root_.sum_of_k_largest_constraint_set_closed <;> assumption

#print axioms recovered_4
abbrev sum_of_k_largest_constraint_set_closed := @recovered_4

theorem recovered_5 (k : ℕ) :
    Convex ℝ (sum_of_k_largest_constraint_set ι k) := by
  first
  | exact _root_.sum_of_k_largest_constraint_set_convex
  | exact _root_.sum_of_k_largest_constraint_set_convex (k := k)
  | solve | apply _root_.sum_of_k_largest_constraint_set_convex <;> assumption

#print axioms recovered_5
abbrev sum_of_k_largest_constraint_set_convex := @recovered_5
variable {ι}

/-  The coordinates of `x`, enumerated through the canonical finite-index equivalence
`Fintype.equivFin ι`. This is an internal presentation device for the sorted-list formula and does
not add new mathematical structure. -/

private def recovered_6 (x : E) : List ℝ :=
  List.ofFn fun i : Fin (Fintype.card ι) ↦ x ((Fintype.equivFin ι).symm i)

/-  The function `x ↦ x_[1] + ··· + x_[k]`, realized as the sum of the first `k` entries of the
decreasing rearrangement of the coordinates of `x`. The sorted-list realization stays internal to
this file through `coordinateList`; the public API is the function itself together with the
support-function and proximal formulas below. -/

example : @recovered_6 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.coordinateList") := rfl
#print axioms recovered_6
abbrev coordinateList := @recovered_6

def recovered_7 (k : ℕ) (x : E) : ℝ :=
  (((coordinateList x).mergeSort (· ≥ ·)).take k).sum

/-  Helper for Example 6.50: sort the coordinate/value pairs by descending value, breaking ties by
the original coordinate order through `zipIdx`. -/

example : @recovered_7 = @_root_.sum_of_k_largest_values := rfl
#print axioms recovered_7
abbrev sum_of_k_largest_values := @recovered_7

private def recovered_8 (x : E) : List (ℝ × ℕ) :=
  (coordinateList x).zipIdx.mergeSort (List.zipIdxLE fun a b : ℝ ↦ decide (a ≥ b))

/-  Helper for Example 6.50: the ranked coordinate/value list has one entry for each coordinate. -/

example : @recovered_8 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs") := rfl
#print axioms recovered_8
abbrev ranked_coordinate_pairs := @recovered_8

private theorem recovered_9 (x : E) :
    (ranked_coordinate_pairs x).length = Fintype.card ι := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_length")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_length") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_length") <;> assumption

#print axioms recovered_9
abbrev ranked_coordinate_pairs_length := @recovered_9

private theorem recovered_10 (x : E) :
    (ranked_coordinate_pairs x).map Prod.fst =
      (coordinateList x).mergeSort (fun a b : ℝ ↦ decide (a ≥ b)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_map_fst")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_map_fst") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_map_fst") <;> assumption

#print axioms recovered_10
abbrev ranked_coordinate_pairs_map_fst := @recovered_10

private theorem recovered_11 (x : E) :
    ((ranked_coordinate_pairs x).map Prod.snd).Nodup := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_indices_nodup")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_indices_nodup") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_indices_nodup") <;> assumption

#print axioms recovered_11
abbrev ranked_coordinate_pairs_indices_nodup := @recovered_11

private theorem recovered_12 (x : E) (i : Fin (Fintype.card ι)) :
    i.1 < (ranked_coordinate_pairs x).length := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_pos_lt")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_pos_lt") (x := x) (i := i)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_pos_lt") <;> assumption

#print axioms recovered_12
abbrev ranked_coordinate_pairs_pos_lt := @recovered_12

private def recovered_13 (x : E) (i : Fin (Fintype.card ι)) :
    Fin (ranked_coordinate_pairs x).length :=
  ⟨i.1, ranked_coordinate_pairs_pos_lt x i⟩

/-  Helper for Example 6.50: the same rank position also indexes the projected index list. -/

example : @recovered_13 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_pos") := rfl
#print axioms recovered_13
abbrev ranked_coordinate_pairs_pos := @recovered_13

private theorem recovered_14 (x : E) (i : Fin (Fintype.card ι)) :
    i.1 < ((ranked_coordinate_pairs x).map Prod.snd).length := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_snd_pos_lt")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_snd_pos_lt") (x := x) (i := i)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_snd_pos_lt") <;> assumption

#print axioms recovered_14
abbrev ranked_coordinate_pairs_snd_pos_lt := @recovered_14

private def recovered_15 (x : E) (i : Fin (Fintype.card ι)) :
    Fin ((ranked_coordinate_pairs x).map Prod.snd).length :=
  ⟨i.1, ranked_coordinate_pairs_snd_pos_lt x i⟩

/-  Helper for Example 6.50: every ranked pair index lies in the canonical range
`0, …, card ι - 1`. -/

example : @recovered_15 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_snd_pos") := rfl
#print axioms recovered_15
abbrev ranked_coordinate_pairs_snd_pos := @recovered_15

private theorem recovered_16 (x : E) (i : Fin (Fintype.card ι)) :
    ((ranked_coordinate_pairs x).get (ranked_coordinate_pairs_pos x i)).2 < Fintype.card ι := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_index_lt")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_index_lt") (x := x) (i := i)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_index_lt") <;> assumption

#print axioms recovered_16
abbrev ranked_coordinate_pairs_index_lt := @recovered_16

private def recovered_17 (x : E) (i : Fin (Fintype.card ι)) : Fin (Fintype.card ι) :=
  ⟨((ranked_coordinate_pairs x).get (ranked_coordinate_pairs_pos x i)).2,
    ranked_coordinate_pairs_index_lt x i⟩

/-  Helper for Example 6.50: the ranked index map is injective, so it is a genuine permutation of
the coordinate set. -/

example : @recovered_17 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_perm") := rfl
#print axioms recovered_17
abbrev ranked_coordinate_perm := @recovered_17

private theorem recovered_18 (x : E) :
    Function.Injective (ranked_coordinate_perm x) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_perm_injective")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_perm_injective") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_perm_injective") <;> assumption

#print axioms recovered_18
abbrev ranked_coordinate_perm_injective := @recovered_18

private theorem recovered_19
    (x : E) (i : Fin (Fintype.card ι)) :
    x ((Fintype.equivFin ι).symm (ranked_coordinate_perm x i)) =
      ((ranked_coordinate_pairs x).get (ranked_coordinate_pairs_pos x i)).1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.coordinate_at_ranked_coordinate_perm_eq_ranked_value")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.coordinate_at_ranked_coordinate_perm_eq_ranked_value") (x := x) (i := i)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.coordinate_at_ranked_coordinate_perm_eq_ranked_value") <;> assumption

#print axioms recovered_19
abbrev coordinate_at_ranked_coordinate_perm_eq_ranked_value := @recovered_19

private theorem recovered_20 (k : ℕ) (x : E) :
    sum_of_k_largest_values k x = (((ranked_coordinate_pairs x).take k).map Prod.fst).sum := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.sum_of_k_largest_values_eq_sum_ranked_prefix")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.sum_of_k_largest_values_eq_sum_ranked_prefix") (k := k) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.sum_of_k_largest_values_eq_sum_ranked_prefix") <;> assumption

#print axioms recovered_20
abbrev sum_of_k_largest_values_eq_sum_ranked_prefix := @recovered_20

private theorem recovered_21 (x y : E) :
    ((toDualMap ℝ E x) y : ℝ) =
      ∑ j : Fin (Fintype.card ι),
        ((ranked_coordinate_pairs x).get (ranked_coordinate_pairs_pos x j)).1 *
          y ((Fintype.equivFin ι).symm (ranked_coordinate_perm x j)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.inner_eq_sum_ranked_coordinates")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.inner_eq_sum_ranked_coordinates") (x := x) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.inner_eq_sum_ranked_coordinates") <;> assumption

#print axioms recovered_21
abbrev inner_eq_sum_ranked_coordinates := @recovered_21

private def recovered_22 (x : E) (j : Fin (Fintype.card ι)) : ℝ :=
  ((ranked_coordinate_pairs x).get (ranked_coordinate_pairs_pos x j)).1

/-  Helper for Example 6.50: enumerating `ranked_value x` by `List.ofFn` recovers the value
projection of the ranked coordinate pair list. -/

example : @recovered_22 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_value") := rfl
#print axioms recovered_22
abbrev ranked_value := @recovered_22

private theorem recovered_23 (x : E) :
    List.ofFn (ranked_value x) = (ranked_coordinate_pairs x).map Prod.fst := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ofFn_ranked_value")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ofFn_ranked_value") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ofFn_ranked_value") <;> assumption

#print axioms recovered_23
abbrev ofFn_ranked_value := @recovered_23

private theorem recovered_24 (x : E) : Antitone (ranked_value x) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_value_antitone")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_value_antitone") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_value_antitone") <;> assumption

#print axioms recovered_24
abbrev ranked_value_antitone := @recovered_24

private theorem recovered_25 (k : ℕ) (x : E) :
    (((ranked_coordinate_pairs x).take k).map Prod.fst).sum =
      ∑ j : Fin (Fintype.card ι), if (j : ℕ) < k then ranked_value x j else 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.sum_take_ranked_values_eq_prefix_indicator")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.sum_take_ranked_values_eq_prefix_indicator") (k := k) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.sum_take_ranked_values_eq_prefix_indicator") <;> assumption

#print axioms recovered_25
abbrev sum_take_ranked_values_eq_prefix_indicator := @recovered_25

private noncomputable def recovered_26 (x : E) :
    Fin (Fintype.card ι) ≃ Fin (Fintype.card ι) :=
  Equiv.ofBijective (ranked_coordinate_perm x)
    ((Finite.injective_iff_bijective).mp (ranked_coordinate_perm_injective x))

/-  Helper for Example 6.50: the top-`k` ranked indicator is the `0/1` vector supported on the
first `k` coordinates in ranked order. -/

example : @recovered_26 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_equiv") := rfl
#print axioms recovered_26
noncomputable abbrev ranked_coordinate_equiv := @recovered_26

private def recovered_27 (x : E) (k : ℕ) : E :=
  WithLp.toLp 2 fun i ↦
    if (((ranked_coordinate_equiv x).symm (Fintype.equivFin ι i) :
          Fin (Fintype.card ι)) : ℕ) < k then (1 : ℝ) else 0

/-  Helper for Example 6.50: the top-`k` ranked indicator has coordinate sum `k`. -/

example : @recovered_27 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.top_ranked_indicator") := rfl
#print axioms recovered_27
abbrev top_ranked_indicator := @recovered_27

private theorem recovered_28 (x : E) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    ∑ i : ι, top_ranked_indicator x k i = k := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.top_ranked_indicator_sum")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.top_ranked_indicator_sum") (x := x) (k := k) (hk := hk)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.top_ranked_indicator_sum") <;> assumption

#print axioms recovered_28
abbrev top_ranked_indicator_sum := @recovered_28

private theorem recovered_29 (x : E) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    top_ranked_indicator x k ∈ sum_of_k_largest_constraint_set ι k := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.top_ranked_indicator_mem_constraint_set")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.top_ranked_indicator_mem_constraint_set") (x := x) (k := k) (hk := hk)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.top_ranked_indicator_mem_constraint_set") <;> assumption

#print axioms recovered_29
abbrev top_ranked_indicator_mem_constraint_set := @recovered_29

private theorem recovered_30 (x : E) (k : ℕ)
    (j : Fin (Fintype.card ι)) :
    top_ranked_indicator x k ((Fintype.equivFin ι).symm (ranked_coordinate_perm x j)) =
      if (j : ℕ) < k then (1 : ℝ) else 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.top_ranked_indicator_value_at_rank")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.top_ranked_indicator_value_at_rank") (x := x) (k := k) (j := j)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.top_ranked_indicator_value_at_rank") <;> assumption

#print axioms recovered_30
abbrev top_ranked_indicator_value_at_rank := @recovered_30

private theorem recovered_31
    {k : ℕ} (x : E) :
    ((toDualMap ℝ E x) (top_ranked_indicator x k) : ℝ) = sum_of_k_largest_values k x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.top_ranked_indicator_attains_sum_of_k_largest_values")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.top_ranked_indicator_attains_sum_of_k_largest_values") (k := k) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.top_ranked_indicator_attains_sum_of_k_largest_values") <;> assumption

#print axioms recovered_31
abbrev top_ranked_indicator_attains_sum_of_k_largest_values := @recovered_31

private theorem recovered_32
    {n k : ℕ} (hk0 : 0 < k) (hk : k ≤ n) (a b : Fin n → ℝ)
    (ha : Antitone a) (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1)
    (hsum : ∑ j : Fin n, b j = k) :
    (∑ j : Fin n, a j * b j) ≤ ∑ j : Fin n, if (j : ℕ) < k then a j else 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.sum_mul_le_ranked_prefix_of_boxed_weights")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.sum_mul_le_ranked_prefix_of_boxed_weights") (n := n) (k := k) (hk0 := hk0) (hk := hk) (a := a) (b := b) (ha := ha) (hb0 := hb0) (hb1 := hb1) (hsum := hsum)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.sum_mul_le_ranked_prefix_of_boxed_weights") <;> assumption

#print axioms recovered_32
abbrev sum_mul_le_ranked_prefix_of_boxed_weights := @recovered_32

private theorem recovered_33
    {k : ℕ} (hk : k ≤ Fintype.card ι) (x y : E)
    (hy : y ∈ sum_of_k_largest_constraint_set ι k) :
    ((toDualMap ℝ E x) y : ℝ) ≤ sum_of_k_largest_values k x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.inner_le_sum_of_k_largest_values_of_mem_constraint_set")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.inner_le_sum_of_k_largest_values_of_mem_constraint_set") (k := k) (hk := hk) (x := x) (y := y) (hy := hy)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.inner_le_sum_of_k_largest_values_of_mem_constraint_set") <;> assumption

#print axioms recovered_33
abbrev inner_le_sum_of_k_largest_values_of_mem_constraint_set := @recovered_33

theorem recovered_34
    {k : ℕ} (hk : k ≤ Fintype.card ι) (x : E) :
    (sum_of_k_largest_values k x : EReal) =
      support_function (sum_of_k_largest_constraint_set ι k) (toDualMap ℝ E x) := by
  first
  | exact _root_.sum_of_k_largest_values_eq_support_function_constraint_set
  | exact _root_.sum_of_k_largest_values_eq_support_function_constraint_set (k := k) (hk := hk) (x := x)
  | solve | apply _root_.sum_of_k_largest_values_eq_support_function_constraint_set <;> assumption

#print axioms recovered_34
abbrev sum_of_k_largest_values_eq_support_function_constraint_set := @recovered_34

theorem recovered_35
    {k : ℕ} (hk : k ≤ Fintype.card ι) (lam : ℝ) (hlam : 0 < lam) (x : E) :
    prox[fun y : E ↦ (lam : EReal) * (sum_of_k_largest_values k y : EReal)] x
      =
        {x - lam •
          (metricProjectionOfComplete
            (sum_of_k_largest_constraint_set ι k)
            (sum_of_k_largest_constraint_set_nonempty ι hk)
            (sum_of_k_largest_constraint_set_closed ι k).isComplete
            (sum_of_k_largest_constraint_set_convex ι k)
            (lam⁻¹ • x) : E)} := by
  first
  | exact _root_.prox_sum_of_k_largest_values_eq_singleton_sub_smul_metricProjection
  | exact _root_.prox_sum_of_k_largest_values_eq_singleton_sub_smul_metricProjection (k := k) (hk := hk) (lam := lam) (hlam := hlam) (x := x)
  | solve | apply _root_.prox_sum_of_k_largest_values_eq_singleton_sub_smul_metricProjection <;> assumption

#print axioms recovered_35
abbrev prox_sum_of_k_largest_values_eq_singleton_sub_smul_metricProjection := @recovered_35
end


end


end Recovery_F_371d41a020d52b2fee8550e3
