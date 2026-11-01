import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_16
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_6
import ReasLib.Analysis.Convex.SubdifferentialSum
import Batteries.Tactic.Alias

open scoped BigOperators Pointwise

universe u v

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type v} [Fintype ι]

/- Theorem 3.18: algebraic-dual finite-sum rule under a common intrinsic-interior qualification. -/
#check (Subdifferential.sum_eq_of_intrinsicInterior :
  ∀ (f : ι → E → EReal) (x : E)
  (h_ne_bot : ∀ i, ∀ y : E, f i y ≠ ⊥)
  (hconvex : ∀ i, is_convex_function (f i))
  (hqual : (⋂ i, intrinsicInterior ℝ (effective_domain (f i))).Nonempty),
  ∂ (fun y ↦ ∑ i, f i y)(x) = ∑ i, ∂ (f i)(x))

/- Theorem 3.18: continuous-dual finite-sum rule under a common intrinsic-interior qualification. -/
#check (StrongDualSubdifferential.sum_eq_of_intrinsicInterior :
  ∀ (f : ι → E → EReal) (x : E)
  (h_ne_bot : ∀ i, ∀ y : E, f i y ≠ ⊥)
  (hconvex : ∀ i, is_convex_function (f i))
  (hqual : (⋂ i, intrinsicInterior ℝ (effective_domain (f i))).Nonempty),
  strongDualSubdifferential (fun y ↦ ∑ i, f i y) x =
    ∑ i, strongDualSubdifferential (f i) x)

/-- Theorem 3.18: the subdifferential of a finite sum of convex functions that avoid bottom
and share an intrinsic-interior effective-domain point is the sum of their subdifferentials. -/
alias subdifferential_finset_sum_eq_sum_subdifferential_of_nonempty_iInter_relativeInterior :=
  Subdifferential.sum_eq_of_intrinsicInterior

/-- Theorem 3.18: the continuous-dual subdifferential of a finite sum of convex functions
that avoid bottom and share an intrinsic-interior effective-domain point is the sum of their
continuous-dual subdifferentials. -/
alias strongDualSubdifferential_finset_sum_eq_sum_of_nonempty_iInter_relativeInterior :=
  StrongDualSubdifferential.sum_eq_of_intrinsicInterior

end
