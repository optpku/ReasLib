import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_10
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_24
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_9
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_46
import ReasLib.MergeRecovery.PrivateAccess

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

/- The capped-simplex constraint set from Example 6.50:
`{y | ∑ i, y i = k, 0 ≤ y i ≤ 1}`. -/
variable {ι}

/- The coordinates of `x`, enumerated through the canonical finite-index equivalence
`Fintype.equivFin ι`. This is an internal presentation device for the sorted-list formula and does
not add new mathematical structure. -/
private def source0_coordinateList (x : E) : List ℝ :=
  List.ofFn fun i : Fin (Fintype.card ι) ↦ x ((Fintype.equivFin ι).symm i)

/- The function `x ↦ x_[1] + ··· + x_[k]`, realized as the sum of the first `k` entries of the
decreasing rearrangement of the coordinates of `x`. The sorted-list realization stays internal to
this file through `coordinateList`; the public API is the function itself together with the
support-function and proximal formulas below. -/
private def source0_ranked_coordinate_pairs (x : E) : List (ℝ × ℕ) :=
  (source0_coordinateList x).zipIdx.mergeSort (List.zipIdxLE fun a b : ℝ ↦ decide (a ≥ b))

/- Helper for Example 6.50: the ranked coordinate/value list has one entry for each coordinate. -/
private def source0_ranked_coordinate_pairs_pos (x : E) (i : Fin (Fintype.card ι)) :
    Fin (source0_ranked_coordinate_pairs x).length :=
  ⟨i.1, (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_pos_lt") x i⟩

/- Helper for Example 6.50: the same rank position also indexes the projected index list. -/
private def source0_ranked_coordinate_pairs_snd_pos (x : E) (i : Fin (Fintype.card ι)) :
    Fin ((source0_ranked_coordinate_pairs x).map Prod.snd).length :=
  ⟨i.1, (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_snd_pos_lt") x i⟩

/- Helper for Example 6.50: every ranked pair index lies in the canonical range
`0, …, card ι - 1`. -/
private def source0_ranked_coordinate_perm (x : E) (i : Fin (Fintype.card ι)) : Fin (Fintype.card ι) :=
  ⟨((source0_ranked_coordinate_pairs x).get (source0_ranked_coordinate_pairs_pos x i)).2,
    (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_pairs_index_lt") x i⟩

/- Helper for Example 6.50: the ranked index map is injective, so it is a genuine permutation of
the coordinate set. -/
private def source0_ranked_value (x : E) (j : Fin (Fintype.card ι)) : ℝ :=
  ((source0_ranked_coordinate_pairs x).get (source0_ranked_coordinate_pairs_pos x j)).1

/- Helper for Example 6.50: enumerating `ranked_value x` by `List.ofFn` recovers the value
projection of the ranked coordinate pair list. -/
private noncomputable def source0_ranked_coordinate_equiv (x : E) :
    Fin (Fintype.card ι) ≃ Fin (Fintype.card ι) :=
  Equiv.ofBijective (source0_ranked_coordinate_perm x)
    ((Finite.injective_iff_bijective).mp ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_50.0.ranked_coordinate_perm_injective") x))

/- Helper for Example 6.50: the top-`k` ranked indicator is the `0/1` vector supported on the
first `k` coordinates in ranked order. -/
private def source0_top_ranked_indicator (x : E) (k : ℕ) : E :=
  WithLp.toLp 2 fun i ↦
    if (((source0_ranked_coordinate_equiv x).symm (Fintype.equivFin ι i) :
          Fin (Fintype.card ι)) : ℕ) < k then (1 : ℝ) else 0

/- Helper for Example 6.50: the top-`k` ranked indicator has coordinate sum `k`. -/
end
