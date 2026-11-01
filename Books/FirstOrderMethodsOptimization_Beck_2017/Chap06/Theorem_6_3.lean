import ReasLib.Optimization.Proximal.Basic
import ReasLib.Optimization.Proximal.Defs
import ReasLib.Optimization.Proximal.Existence
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.FunProp
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Corollary_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_6
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1

-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

open Set Filter EuclideanGeometry

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/- Theorem 6.3 is `source-facing` for the chapter's proximal-operator API. The domain is convex
analysis for extended-real-valued functions on a proper real inner product space. The owner
sampling in the minimal semantic closure is:

- `IsProperExtendedRealFunction` from Definition 2.5 for properness,
- `is_convex_function` from Definition 2.6 for convexity,
- `proximal_objective` and the set-valued owner `prox[f]` from Definition 6.1,
- the `[ProperSpace E]` ambient existence owner already used upstream in Theorem 6.4.

Accordingly, this file should not duplicate local definitions of effective domain, properness,
convexity, or the proximal objective. The public statement is the textbook singleton claim for the
proximal set itself, while the minimizer predicate `IsMinOn` remains the canonical derived view via
`mem_proximal_mapping_iff`. -/

-- Proof sketch: on a proper real inner product space, the quadratic penalty in
-- `proximal_objective f x` is closed, coercive, and `1`-strongly convex. Theorem 6.4 gives
-- existence of a proximal minimizer, and strict convexity of the quadratic term makes that
-- minimizer unique after adding the proper closed convex function `f`. Rewriting with
-- `mem_proximal_mapping_iff` identifies the proximal set with the singleton containing that
-- minimizer.
/- Helper for Theorem 6.3: if `f` is lower semicontinuous, then adding the continuous quadratic
penalty preserves lower semicontinuity of the proximal objective. -/
#check (_root_.lowerSemicontinuous_proximal_objective :
    ∀ {f : E → EReal}, LowerSemicontinuous f → ∀ x : E,
      LowerSemicontinuous (proximal_objective f x))

/- Helper for Theorem 6.3: for a proper convex function, the proximal objective at any base point
is coercive because the quadratic term dominates the affine lower support of `f` at a relative-
interior point of its effective domain. -/
#check (_root_.proximal_objective_coercive_of_proper_convex :
    ∀ (f : E → EReal), IsProperExtendedRealFunction f → is_convex_function f → ∀ x : E,
      IsCoerciveExtendedRealFunction (proximal_objective f x))

/- Helper for Theorem 6.3: two proximal points at the same base point must coincide, because the
quadratic penalty strictly improves at the midpoint unless the points are equal. -/
#check (_root_.eq_of_mem_proximal_mapping_of_mem_proximal_mapping :
    ∀ (f : E → EReal), IsProperExtendedRealFunction f → is_convex_function f →
      ∀ x y z : E, y ∈ prox[f] x → z ∈ prox[f] x → y = z)

/- Theorem 6.3: if `f` is a proper closed convex extended-real-valued function, then the proximal
set `prox[f] x` is a singleton for every `x`. This is the chapter's set-valued rendering of the
textbook point-valued proximal map `prox_f(x)`. The ambient assumption `[ProperSpace E]` is the
canonical abstraction replacing the explicit finite-dimensional Euclidean model from the textbook
proof route. -/
#check (_root_.prox_eq_singleton_of_proper_closed_convex :
    ∀ (f : E → EReal), IsProperExtendedRealFunction f → LowerSemicontinuous f →
      is_convex_function f → ∀ x : E, ∃ y : E, prox[f] x = {y})
end
