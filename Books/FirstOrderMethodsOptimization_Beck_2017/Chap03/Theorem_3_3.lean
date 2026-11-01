import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_42
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_9
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_6
import ReasLib.Analysis.Normed.Dual
import ReasLib.Analysis.Convex.Subdifferential
import ReasLib.Analysis.Convex.SubdifferentialExistence
import ReasLib.Analysis.Convex.SubdifferentialBounded
import ReasLib.Analysis.MetricSpace.Lipschitz
import ReasLib.Analysis.Convex.Subdifferential.Basic
import ReasLib.Analysis.Convex.Subdifferential.Existence
import ReasLib.Analysis.Convex.Subdifferential.Bounded

universe u

section

open Bornology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Helper for Theorem 3.3: the Chapter 1 dual norm of the algebraic-dual view of a strong-dual
vector agrees with its operator norm. -/
#check (_root_.dualNorm_coeStrongDual_eq_norm : ∀ (g : StrongDual ℝ E),
    dualNorm ((g : Module.Dual ℝ E)) = ‖g‖)

/- Helper for Theorem 3.3: at effective-domain points where `f` is finite from below, the
owner subgradient inequality can be read in `ℝ`. -/
#check (_root_.subgradient_eval_le_toReal_sub : ∀ (f : E → EReal) (x y : E) (h_ne_bot : ∀ z ∈ effective_domain f, f z ≠ ⊥)
    (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x)),
    g (y - x) ≤ (f y).toReal - (f x).toReal)

/- Helper for Theorem 3.3: a Lipschitz constant on a set bounds the real difference quotient
between any two points of that set. -/
#check (_root_.abs_toReal_sub_le_mul_dist_of_lipschitzOnWith : ∀
    (f : E → EReal) {s : Set E} {L : NNReal}
    (hLip : LipschitzOnWith L (fun z ↦ (f z).toReal) s) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s),
    |(f y).toReal - (f x).toReal| ≤ (L : ℝ) * dist y x)

/- Helper for Theorem 3.3: a Lipschitz bound on a closed ball around `x` bounds every
strong-dual subgradient at `x` by the same dual-ball radius. -/
#check (_root_.mem_closedBall_of_mem_strongDualSubdifferential_of_lipschitzOnWith : ∀ (f : E → EReal) (x : E) (h_ne_bot : ∀ y ∈ effective_domain f, f y ≠ ⊥)
    {r : ℝ} (hr_pos : 0 < r) {L : NNReal}
    (hdom : Metric.closedBall x r ⊆ effective_domain f)
    (hLip : LipschitzOnWith L (fun y ↦ (f y).toReal) (Metric.closedBall x r))
    {g : StrongDual ℝ E} (hg : g ∈ ∂ₛf(x)),
    g ∈ Metric.closedBall (0 : StrongDual ℝ E) L)

/- Interior-point existence companion for Theorem 3.3 (1): for a convex extended-real-valued
function, the subdifferential at an
interior point of the effective domain is nonempty. -/
#check (_root_.subdifferential_nonempty_at_interior_point : ∀ (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (effective_domain f)),
    (∂ f(x)).Nonempty)

/- Theorem 3.3 (2): for a convex extended-real-valued function that never takes the value `⊥` on
its effective domain, the continuous-dual view of the subdifferential at an interior point of the
effective domain is bounded in the dual norm. -/
#check (_root_.subdifferential_bounded_at_interior_point : ∀ (f : E → EReal) (x : E) (h_ne_bot : ∀ y ∈ effective_domain f, f y ≠ ⊥)
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)),
    IsBounded (∂ₛ f(x)))

/- Bridge companion: the strong-dual subdifferential at an interior point lies in some closed
dual ball. -/
#check (_root_.strongDualSubdifferential_subset_closedBall_at_interior_point : ∀ (f : E → EReal) (x : E) (h_ne_bot : ∀ y ∈ effective_domain f, f y ≠ ⊥)
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)),
    ∃ R : ℝ, ∂ₛ f(x) ⊆ Metric.closedBall (0 : StrongDual ℝ E) R)

end
