import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_12
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_4
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_11
import ReasLib.MergeRecovery.PrivateAccess

universe u

open scoped BigOperators
open Metric
open Bornology
open InnerProductSpace (toDualMap)

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Algorithm 8.11 is `source-facing`: it specializes the projected subgradient iteration to a
finite-sum objective by summing one chosen component subgradient from each summand and normalizing
the step by the norm of that aggregate. The projection owner remains `metricProjection`, but the
stepsize depends on the current iterate, so the public algorithm is most naturally given by a
direct recursive definition rather than by repackaging `projected_subgradient_method` from
Algorithm 8.3. -/

/- The aggregate subgradient selected at iteration `k` is the sum of the chosen component
subgradients for the finite-sum objective. -/
def source0_finite_sum_projected_subgradient_method_is_admissible {m : ℕ}
    (f : Fin m → E → ℝ) (C : Set E)
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (Θ : ℝ) (g : ℕ → C → Fin m → E) (x0 : C) : Prop :=
  ∀ k,
    (∀ i : Fin m,
      g k (finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 k) i ∈
        innerProductSubdifferentialAt (f i)
          (finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 k :
            E)) ∧
    finite_sum_selected_subgradient g k
        (finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 k) ≠ 0

section

variable {m : ℕ}
variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
variable (Θ : ℝ) (g : ℕ → C → Fin m → E) (x0 : C)

local notation "x[" k "]" =>
  finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 k

-- Proof sketch: unfold the recursive definition of
-- `finite_sum_projected_subgradient_method` at `0`.
/- The finite-sum projected-subgradient sequence starts at the prescribed feasible initial
point. -/
theorem source0_finite_sum_projected_subgradient_method_component_mem
    {f : Fin m → E → ℝ}
    (h :
      source0_finite_sum_projected_subgradient_method_is_admissible
        f C hC_nonempty hC_closed hC_convex Θ g x0)
    (k : ℕ) (i : Fin m) :
    g k (x[k]) i ∈ innerProductSubdifferentialAt (f i) (x[k] : E) := by
  -- The admissibility predicate stores componentwise subgradient membership in its first clause.
  exact (h k).1 i

-- Proof sketch: unfold `finite_sum_projected_subgradient_method_is_admissible` and read off the
-- nonvanishing clause at the index `k`.
/- Under the admissibility condition, the aggregate chosen subgradient at iteration `k` is
nonzero, so the normalization factor in Algorithm 8.11 is well defined. -/
theorem source0_finite_sum_projected_subgradient_method_aggregate_ne_zero
    {f : Fin m → E → ℝ}
    (h :
      source0_finite_sum_projected_subgradient_method_is_admissible
        f C hC_nonempty hC_closed hC_convex Θ g x0)
    (k : ℕ) :
    ∑ i : Fin m, g k (x[k]) i ≠ 0 := by
  -- The admissibility predicate stores the nonvanishing aggregate subgradient as its second clause.
  exact (h k).2

end

end
