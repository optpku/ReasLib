/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InnerProductSpace.OrthantProjection

/-!
# The orthant projector for (9.16)

The feasible set in (9.16) is the coordinatewise nonnegative orthant in real
Euclidean space. Its Euclidean projector maps every vector into this closed
convex set and fixes every feasible vector.
-/

/- vogel | Chap09.Prop_9_15 | ComputationalMethodsInverseProblems_Vogel_2002.Chap09.Prop_9_15.Projector
The orthant projector for (9.16) is the Euclidean nearest-point projection onto
the feasible set.
-/
#check (_root_.NonnegativeOrthant.projector :
  (n : ℕ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

#check (_root_.NonnegativeOrthant.feasibleSet_nonempty :
  ∀ (n : ℕ), (dual_problem_feasible_set n).Nonempty)

#check (_root_.NonnegativeOrthant.closedConvex_feasibleSet :
  ∀ (n : ℕ), Set.ClosedConvex (dual_problem_feasible_set n))

#check (_root_.NonnegativeOrthant.projector_mem_feasibleSet :
  ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n)),
    _root_.NonnegativeOrthant.projector n f ∈ dual_problem_feasible_set n)

#check (_root_.NonnegativeOrthant.projector_eq_proj :
  ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n)),
    _root_.NonnegativeOrthant.projector n f =
      Set.closedConvexProjection (dual_problem_feasible_set n)
        (_root_.NonnegativeOrthant.feasibleSet_nonempty n)
        (_root_.NonnegativeOrthant.closedConvex_feasibleSet n) f)

#check (_root_.NonnegativeOrthant.projector_eq_self_of_mem :
  ∀ (n : ℕ) {f : EuclideanSpace ℝ (Fin n)},
    f ∈ dual_problem_feasible_set n → _root_.NonnegativeOrthant.projector n f = f)
