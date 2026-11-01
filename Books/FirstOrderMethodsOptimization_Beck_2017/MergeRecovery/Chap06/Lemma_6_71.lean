import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_12
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_71
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_24
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap06.Example_6_51
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Indicator
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Extr
import Mathlib.Tactic
import ReasLib.MergeRecovery.PrivateAccess

open scoped BigOperators
open InnerProductSpace (toDualMap)
open WithLp (toLp)

noncomputable section

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℝ ι

/- Lemma 6.71 is `bridge/view`: the sparse-set owner `C_[s]` already lives in
`Definition_6_12`, but the projection owner `P[...]` for this textbook `ℝ^n` result must live on
the Euclidean `ℓ²` owner `E = EuclideanSpace ℝ ι`, not on the raw function space `ι → ℝ`. The
left-hand side therefore uses the canonical transport `toLp 2 '' C_[s]`, while the right-hand side
uses the same transport on the masked coordinate vectors. Example 6.51 already owns the
source-facing function `sum_k_largest_abs` for the sum of the `s` largest absolute coordinates, so
no new sparse-vector owner should be introduced here. -/

-- Proof sketch: write `C_[s]` as the union of the coordinate subspaces supported on subsets
-- `S ⊆ ι` of cardinality `s`. For each such `S`, the projection of `x` onto that subspace is
-- `(↑S : Set ι).indicator x`, and its squared distance to `x` is the sum of the
-- squared absolute values off `S`. Minimizing that residual is equivalent to maximizing
-- `∑ i in S, |x i|`, so the minimizing supports are exactly those whose absolute-value sum equals
-- `sum_k_largest_abs s x`. The resulting projection set is therefore the image of the
-- set of optimal supports under `S ↦ (↑S : Set ι).indicator x`.
/- Helper for Lemma 6.71: `support_mask S x` keeps the coordinates of `x` on `S` and zeros out
the complement. -/
private def source0_support_mask (S : Finset ι) (x : E) : E :=
  toLp 2 ((↑S : Set ι).indicator x.ofLp)

/- Helper for Lemma 6.71: `support_indicator S` is the `0/1` vector of the support `S`. -/
private def source0_support_indicator (S : Finset ι) : E :=
  toLp 2 fun i ↦ if i ∈ S then (1 : ℝ) else 0

/- Helper for Lemma 6.71: a point belongs to the transported sparse set exactly when it vanishes
outside some support of size `s`. -/
end
