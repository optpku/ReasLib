import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_14
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_20
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap12.Definition_12_19
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.EReal.Basic
import ReasLib.MergeRecovery.PrivateAccess

open scoped BigOperators

noncomputable section

section

variable {n : ℕ}

local notation "En" => EuclideanSpace ℝ (Fin (n + 1))

/- Definition 12.20 is a `bridge/view`: Definition 12.19 already owns the adjacent-edge
one-dimensional total-variation penalty and its denoising objective, while Definition 12.14
already recalls the canonical finite-sum/composite owner layer.

Domain sampling in the surrounding Chapter 12 API identifies:
- `source-facing`: the alternating even-edge and odd-edge pieces of the one-dimensional TV
  regularizer;
- `core/canonical`: `one_dimensional_total_variation` and
  `one_dimensional_total_variation_denoising_objective` from Definition 12.19;
- `core/canonical`: `finite_sum_objective` and `composite_model_objective`, recalled in
  Definition 12.14;
- `bridge/view`: the two-block family formed from the even-edge and odd-edge penalties.

Primitive data here are rebuilt locally from Definition 12.19: this file defines the even-start
and odd-start adjacent-edge subfamilies of `D[n + 1]` together with their split penalties, then
packages those canonical split blocks into the later finite-sum bridge API relating
Definition 12.19 to Definition 12.14. -/

-- Proof sketch: if `i < (n + 1) / 2`, then `2 i < n`; this is exactly the range condition for
-- the even-start adjacent edges of `D[n + 1]`.
/- Helper for Definition 12.20: the `i`-th even-starting adjacent edge gives a valid edge index
for the one-dimensional TV difference operator on `ℝ^(n+1)`. -/
local notation "G[" lam "]" =>
  (![one_dimensional_total_variation_split_even_edge_penalty lam,
    one_dimensional_total_variation_split_odd_edge_penalty lam] :
      Fin 2 → En → EReal)

/- Evaluating the canonical finite-sum aggregate of the two split penalties gives the sum of the
even-edge and odd-edge blocks. -/
private def source0_alternating_edge_index :
    Fin ((n + 1) / 2) ⊕ Fin (n / 2) → Fin n :=
  Sum.elim
    (fun i ↦ one_dimensional_total_variation_split_even_edge i)
    (fun i ↦ one_dimensional_total_variation_split_odd_edge i)

/- Helper for Definition 12.20: the parity split of adjacent-edge indices is bijective. -/
theorem total_variation_eq_even_odd_edge_abs_sum
    (x : En) :
    source0_one_dimensional_total_variation x =
      (∑ i : Fin ((n + 1) / 2),
        |D[n + 1] x (one_dimensional_total_variation_split_even_edge i)|) +
      (∑ i : Fin (n / 2),
        |D[n + 1] x (one_dimensional_total_variation_split_odd_edge i)|) := by
  -- Expand the `ℓ¹` norm of the first-difference vector and apply the parity split.
  rw [source0_one_dimensional_total_variation, EuclideanSpace.l1Norm_eq_sum_abs]
  exact adjacent_edge_abs_sum_eq_even_edge_abs_sum_add_odd_edge_abs_sum x

/- The full one-dimensional total-variation penalty splits into the sum of the even-edge and
odd-edge penalties. -/
theorem source0_one_dimensional_total_variation_penalty_eq_split_penalties
    (lam : PosReal) (x : En) :
    ↑((lam : ℝ) * source0_one_dimensional_total_variation x) =
      one_dimensional_total_variation_split_even_edge_penalty lam x +
        one_dimensional_total_variation_split_odd_edge_penalty lam x := by
  -- Rewrite both split penalties into their defining scaled edge sums.
  rw [one_dimensional_total_variation_split_even_edge_penalty_apply,
    one_dimensional_total_variation_split_odd_edge_penalty_apply, ← EReal.coe_add]
  -- Collapse the total-variation term to the same pair of edge blocks before distributing `λ`.
  congr 1
  rw [total_variation_eq_even_odd_edge_abs_sum]
  rw [mul_add]

/- Definition 12.20 [Splitting of the one-dimensional total variation denoising objective]:
the one-dimensional total-variation denoising objective is exactly the Chapter 12.14
two-block composite objective whose block family is given by the even-edge and odd-edge split
penalties. -/
theorem denoising_objective_apply_eq_split_penalties
    (d x : En) (lam : PosReal) :
    one_dimensional_total_variation_denoising_objective d lam x =
      denoising_data_fidelity d x +
        one_dimensional_total_variation_split_even_edge_penalty lam x +
        one_dimensional_total_variation_split_odd_edge_penalty lam x := by
  rw [one_dimensional_total_variation_denoising_fits_dual_block_model,
    composite_model_objective_apply, one_dimensional_total_variation_split_penalties_apply]
  simp [add_assoc]

end
