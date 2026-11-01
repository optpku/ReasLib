import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_1
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_7
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_13
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_2
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_6
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Assumption_10_31
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Remark_10_19
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u}

/- The initial FISTA state determined by the input point `x0`, with
`x^{-1} = x^0 = x0` and `t_0 = 1`. -/
end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/- Algorithm 10.6 is `source-facing` in the chapter's fast proximal-gradient API.

Domain sampling:
- `T[...]` from Definition 10.9 and `fista_momentum_update`, `FISTAState`, and
  `fista_extrapolated_point` from Algorithm 10.13 are already the local owner abstractions for
  the prox-gradient map `T_L`, the momentum update, the triple `(x^{k-1}, x^k, t_k)`, and its
  derived extrapolated point `y^k`;
- `proximal_gradient_backtracking_trial_stepsize` and
  `ProximalGradientBacktrackingGrowthFactor` from Algorithm 10.2 already encode the geometric
  trial family `L_(k-1) η^i` used by B3;
- `proximal_gradient_backtracking_B2_accepts`,
  `proximal_gradient_backtracking_B2_previous_stepsize`, and
  `is_backtracking_procedure_B2_index` from Algorithm 10.3 are already the chapter owners for the
  quadratic upper-model acceptance test, the recursion for the previous accepted stepsize, and the
  minimal accepted trial index;
- `uses_proximal_gradient_Lf_stepsize_rule` from Remark 10.19 is already the chapter owner for
  the exact constant rule `L_k = L_f`.

The genuinely new content here is the variable-stepsize FISTA recursion, together with the B3
stepsize rule along the extrapolated sequence and the two admissible stepsize regimes. The public
API therefore reuses the existing owner abstractions and adds only the general state update and
the B3 rule itself, rather than introducing a second FISTA wrapper package or a parallel B3
acceptance layer. -/

/- One accelerated prox-gradient state update driven by the extrapolated point attached to
`state`: it advances `xCur` to `T_(L)(fista_extrapolated_point state)`, shifts the current
iterate into `xPrev`, and updates the momentum parameter. This matches the constant-stepsize
update from Algorithm 10.13 and remains a useful bridge owner for later accelerated variants. -/
private def source0_fista_state_and_y
    (f : E → ℝ) (g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (x0 : E) (L : ℕ → PosReal) :
    ℕ → FISTAState E × E
  | 0 => (fista_initial_state x0, x0)
  | k + 1 =>
      let (state, yk) := source0_fista_state_and_y f g x0 L k
      let tNext := fista_momentum_update state.tCur
      let xNext := T[L k; f, g] yk
      let nextState : FISTAState E :=
        { xPrev := state.xCur
          xCur := xNext
          tCur := tNext }
      let yNext := xNext + ((state.tCur - 1) / tNext) • (xNext - state.xCur)
      (nextState, yNext)

/- For a real-valued smooth term `f`, a proper closed convex regularizer `g`,
an initial point `x^0 = x0`, and positive curvature estimates `L_k`, the FISTA recursion is the
state sequence whose companion internal recursion stores both the state `(x^(k-1), x^k, t_k)` and
the textbook extrapolated point `y^k`, starts from `(x^0, x^0, 1)` with `y^0 = x^0`, and then
evolves by the source formulas
`x^(k+1) = T_(L_k)(y^k)`, `t_(k+1) = (1 + √(1 + 4 t_k^2)) / 2`, and
`y^(k+1) = x^(k+1) + ((t_k - 1) / t_(k+1)) (x^(k+1) - x^k)`. -/
variable {f : E → ℝ} {g : E → EReal}
variable {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}

namespace IsFastProximalGradientProblem

variable [hproblem : IsFastProximalGradientProblem f g XStar FOpt Lf]

/- Helper for Algorithm 10.6: under Assumption 10.31, the prox-gradient point `T[L; f, g] y`
can be formed using the canonical `g`-regularity data supplied by `hproblem`. -/
end IsFastProximalGradientProblem

end
