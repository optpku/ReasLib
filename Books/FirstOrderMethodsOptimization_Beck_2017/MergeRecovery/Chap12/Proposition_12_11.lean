import FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_10
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_11
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap12.Definition_12_19
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import ReasLib.MergeRecovery.PrivateAccess

open scoped BigOperators
open EuclideanSpace
open WithLp (toLp ofLp)

noncomputable section

section

variable {n : ℕ}

local notation "En" => EuclideanSpace ℝ (Fin n)

/- Proposition 12.11 is `source-facing` in the one-dimensional total-variation examples. Domain
sampling against Proposition 12.10, Chapter 6 Definition 6.1, and the nearby Euclidean finite
product files identifies the following owner split:

- `source-facing`: the two split total-variation penalties `g₁` and `g₂` on `ℝ^n`;
- `core/canonical`: the Chapter 6 proximal-set operator `prox[...]` on `EuclideanSpace ℝ (Fin n)`;
- `bridge/view`: Proposition 12.10's explicit two-coordinate proximal formula, applied
  independently to the disjoint pairs `(0,1), (2,3), ...`, together with the canonical adjacent
  edge endpoint maps from Definition 12.19.

Accordingly, this file keeps the concrete even-edge and odd-edge penalties and the explicit
pairwise correction owner `pair_difference_prox_correction` visible, but it now derives their
indexing from the canonical adjacent-edge owner `D[·]` from Definition 12.19. The public bridge
layer is therefore the even/odd subfamily of `Fin (n - 1)` edge indices, while the main labeled
entry remains the singleton formula for the proximal mapping of `g₁`. The companion definition of
`g₂` is included because the source introduces both split blocks in the same proposition, even
though only `g₁` is analyzed here. -/

-- Proof sketch: if `i < n / 2`, then `2 i + 1 < n`, so `2 i < n - 1`; this is exactly the range
-- condition for an adjacent edge index of `D[n]`.
/- The `i`-th even-starting adjacent edge determines a canonical edge index in `Fin (n - 1)`. -/
private def source0_evenEdgeProxSummand (lam : PosReal) (x : En) (i : Fin (n / 2)) : En :=
  let e := one_dimensional_total_variation_even_edge i
  let l := one_dimensional_total_variation_edge_left e
  let r := one_dimensional_total_variation_edge_right e
  pair_difference_prox_correction lam
      (x l)
      (x r) •
    ((single l (1 : ℝ) : En) - single r (1 : ℝ))

/- The explicit proximal point obtained by applying the two-coordinate correction independently to
all even-start pairs `(0,1), (2,3), ...` and leaving any last unpaired coordinate fixed. -/
namespace OneDimTVEvenEdge
/- Helper for Proposition 12.11: on `ℝ^(n+2)`, the explicit even-edge proximal point is the
pairwise proximal point on the first two coordinates followed by the even-edge proximal point on
the double tail. -/
end OneDimTVEvenEdge

/- Helper for Proposition 12.11: the explicit proximal point is the canonical `prepend_pair`
reassembly of the head-pair proximal point and the recursive tail proximal point. -/
namespace OneDimTVEvenEdge
/- Helper for Proposition 12.11: specializing the objective split to a rebuilt vector records
the source decomposition into a head pair problem and a recursive tail problem. -/
end OneDimTVEvenEdge

/- Helper for Proposition 12.11: the pair proximal objective is always finite, so it can be
cancelled as a real summand in `EReal` inequalities. -/
namespace OneDimTVEvenEdge
/- Helper for Proposition 12.11: on `ℝ^(n+2)`, proximal membership factorizes into the head pair
problem and the recursive double-tail problem. -/
end OneDimTVEvenEdge

-- Proof sketch: use the separability of `one_dimensional_total_variation_even_edge_penalty lam`
-- across the
-- disjoint even-start pairs, apply Proposition 12.10's two-coordinate proximal formula on each
-- block, and reassemble the unique minimizer as the sum of the independent pairwise corrections.
/- Proposition 12.11: for the first split total-variation block
`g₁(x) = λ ∑ |x_(2 i) - x_(2 i + 1)|`, realized on `Fin n` as the even-start adjacent pairs
`(0,1), (2,3), ...`, the proximal mapping is the singleton containing the point obtained by the
explicit pairwise correction formula on each such pair, for the chapter's positive parameter
`lam : PosReal`. -/
end
