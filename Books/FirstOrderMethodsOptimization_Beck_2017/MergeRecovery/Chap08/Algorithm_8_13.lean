import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_13
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap08.Algorithm_8_3
import ReasLib.MergeRecovery.PrivateAccess

universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Algorithm 8.13 is `source-facing`: the textbook defines both the outer iterates `x^k` and the
inner stage points `x^{k,i}` obtained by cycling through the component functions. The canonical
owner for each update remains the chapter projection map `metricProjection`, while the
subgradient-membership and positive-stepsize clauses are separate admissibility conditions on the
chosen directions. Because the source names the inner iterates explicitly, the public API keeps
them visible instead of packaging them into an auxiliary wrapper. -/

/- The inner iterate `x^{k,i}` of the incremental projected subgradient method is obtained by
starting from the outer iterate `x^k` and successively applying the projected updates for the
first `i` components, truncated at `m`. -/
def source0_incremental_projected_subgradient_method_is_admissible {m : ℕ}
    (f : Fin m → E → ℝ) (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) (t : ℕ → ℝ) (g : ℕ → C → Fin m → E) (x0 : C) : Prop :=
  (∀ k, 0 < t k) ∧
    ∀ k (i : Fin m),
      g k
          (incremental_projected_subgradient_inner_iterate
            C hC_nonempty hC_closed hC_convex t g k
            (incremental_projected_subgradient_method
              C hC_nonempty hC_closed hC_convex t g x0 k)
            i)
          i ∈
        innerProductSubdifferentialAt (f i)
          (incremental_projected_subgradient_inner_iterate
            C hC_nonempty hC_closed hC_convex t g k
            (incremental_projected_subgradient_method
              C hC_nonempty hC_closed hC_convex t g x0 k)
            i : E)

section

variable {m : ℕ}
variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
variable (t : ℕ → ℝ) (g : ℕ → C → Fin m → E) (x0 : C)

local notation "x[" k "]" =>
  incremental_projected_subgradient_method C hC_nonempty hC_closed hC_convex t g x0 k

local notation "x[" k "," i "]" =>
  incremental_projected_subgradient_inner_iterate C hC_nonempty hC_closed hC_convex t g k x[k] i

-- Proof sketch: unfold the recursive definition of `incremental_projected_subgradient_method` at
-- `0`.
/- The incremental projected-subgradient sequence starts at the prescribed feasible initial
point. -/
theorem source0_incremental_projected_subgradient_method_stepsize_pos
    {f : Fin m → E → ℝ}
    (h :
      source0_incremental_projected_subgradient_method_is_admissible
        f C hC_nonempty hC_closed hC_convex t g x0)
    (k : ℕ) :
    0 < t k := by
  -- The admissibility predicate stores strict stepsize positivity in its first conjunct.
  exact h.1 k

-- Proof sketch: unfold `incremental_projected_subgradient_method_is_admissible` and specialize
-- the componentwise subgradient clause at the given outer iteration `k` and component `i`.
/- Under the admissibility condition, the chosen component direction at inner stage `i` of outer
iteration `k` is a Euclidean subgradient of the `i`-th summand at the current inner iterate. -/
theorem source0_incremental_projected_subgradient_method_component_mem
    {f : Fin m → E → ℝ}
    (h :
      source0_incremental_projected_subgradient_method_is_admissible
        f C hC_nonempty hC_closed hC_convex t g x0)
    (k : ℕ) (i : Fin m) :
    g k x[k, (i : ℕ)] i ∈
      innerProductSubdifferentialAt (f i) (x[k, (i : ℕ)] : E) := by
  -- The admissibility predicate stores the componentwise subgradient clause in its second field.
  exact h.2 k i

end

end
