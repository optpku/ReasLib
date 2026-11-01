import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap06.Example_6_50
import ReasLib.MergeRecovery.PrivateAccess

open scoped BigOperators
open InnerProductSpace (toDualMap)
open WithLp (toLp)

noncomputable section

section

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι
local notation "unitWeights" => (fun _ : ι ↦ (1 : NNReal))
local notation "unitBox" => (fun _ : ι ↦ (1 : ENNReal))

/- Example 6.51 is `source-facing`: the textbook object is the sum of the `k` largest coordinate
absolute values on `ℝ^n`. Domain sampling in the same chapter shows that the right owner split is:
- `source-facing`: the new function `sum_k_largest_abs`,
- `bridge/view`: Example 6.50's `sum_of_k_largest_values`, applied to the coordinatewise absolute
  value vector,
- `core/canonical`: Definition 6.6's `weighted_l1_box_constraint_set`, together with the chapter
  owners `support_function`, `prox[...]`, and `metricProjection`.
The local file should therefore not re-own the dual constraint set as a bespoke predicate. -/

/- The function sending `x` to the sum of its `k` largest coordinate absolute values. -/
section

variable (k : ℕ)

local notation "C" => weighted_l1_box_constraint_set unitWeights unitBox (k : ℝ)
private def source0_constraintProjectionPoint (y : E) : E :=
  (metricProjection C
    ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.hC_nonempty") k)
    ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.hC_closed") k)
    ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.hC_convex") k)
    y : E)

local notation "P" => source0_constraintProjectionPoint k

/- Helper for Example 6.51: if `k` does not exceed the number of coordinates, any vector with
entries in `[0, 1]` and total mass at most `k` can be enlarged coordinatewise to one with total
mass exactly `k`. -/
end

end
