import FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_10
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_12
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap12.Definition_12_19
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap12.Proposition_12_11
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import ReasLib.MergeRecovery.PrivateAccess

open scoped BigOperators

noncomputable section

section

variable {n : ℕ}

local notation "En" => EuclideanSpace ℝ (Fin n)

open EuclideanSpace
open WithLp (toLp ofLp)

/- Proposition 12.12 is `source-facing`: it computes the proximal mapping of the second split
total-variation block `g₂` introduced in Proposition 12.11.

Domain sampling against the existing chapter API identifies:

- `core/canonical`: `prox[...]` from Chapter 6 and
  `one_dimensional_total_variation_odd_edge_penalty` from Proposition 12.11;
- `bridge/view`: Proposition 12.10's pairwise two-coordinate shrinkage formula, used here through
  `pair_difference_prox_correction` on each odd-start pair `(1,2), (3,4), ...`;
- the finite Euclidean product `EuclideanSpace ℝ (Fin n)` as the chapter's canonical realization
  of `ℝ^n`.

Primitive data are therefore only the existing split-block owner and the pairwise correction.
This file removes the duplicated local two-coordinate and odd-start penalty owners, and keeps only
the new explicit proximal point plus the singleton proximal formula for that canonical owner. -/


private def source0_oddEdgeProxSummand (lam : PosReal) (x : En) (i : Fin ((n - 1) / 2)) : En :=
  let e := one_dimensional_total_variation_odd_edge i
  let l := one_dimensional_total_variation_edge_left e
  let r := one_dimensional_total_variation_edge_right e
  pair_difference_prox_correction lam
      (x l)
      (x r) •
    ((single l (1 : ℝ) : En) - single r (1 : ℝ))

/- The explicit proximal point obtained by applying the two-coordinate shrinkage independently to
all odd-start adjacent pairs `(1,2), (3,4), ...` and leaving the remaining coordinates fixed. -/
end
