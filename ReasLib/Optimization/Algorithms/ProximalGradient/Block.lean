module

public import ReasLib.Algebra.Group.BlockUpdate
public import ReasLib.Analysis.Convex.SeparableSum
public import ReasLib.Analysis.Convex.FunctionScaling
public import ReasLib.Analysis.Optimization.CompositeProblem
public import ReasLib.Optimization.Algorithms.ProximalGradient.Trajectory
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section

universe u v

open scoped BigOperators Gradient

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, AddZeroClass (Ei i)]

/-- Fixing all blocks except the `i`-th one turns the smooth term `f` into the one-block slice
`d ↦ f(block_coordinate_update x i d)`. -/
def block_coordinate_slice (f : ((i : ι) → Ei i) → EReal)
    (x : (i : ι) → Ei i) (i : ι) : Ei i → ℝ :=
  fun d ↦ (f (block_coordinate_update x i d)).toReal

/-- Evaluating the `i`-th block slice at `d` gives
`(f (x + 𝒰[i] d)).toReal`. -/
@[simp] theorem block_coordinate_slice_apply
    (f : ((i : ι) → Ei i) → EReal) (x : (i : ι) → Ei i) (i : ι) (d : Ei i) :
    block_coordinate_slice f x i d = (f (block_coordinate_update x i d)).toReal :=
  rfl

end

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]

/-- The one-block proximal-gradient update determined by the block partial gradient
`block_gradient i x`. -/
def block_partial_prox_grad_point
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (M : Set.Ioi (0 : ℝ)) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) : Ei i :=
  let hg_scaled := scaled_function_proper_closed_convex_of_pos
    (g i) (hg_proper i) (hg_closed i) (hg_convex i)
      ⟨1 / (M : ℝ), by exact one_div_pos.mpr (show 0 < (M : ℝ) from M.2)⟩
  Classical.choose <|
    prox_eq_singleton_of_proper_closed_convex
      ((((⟨1 / (M : ℝ), by exact one_div_pos.mpr (show 0 < (M : ℝ) from M.2)⟩ : Set.Ioi (0 : ℝ)) : EReal) • g i))
      hg_scaled.1
      hg_scaled.2.1
      hg_scaled.2.2
      (x i - (1 / M : ℝ) • block_gradient i x)

/-- The block partial gradient mapping `G^i_M(x)` is the stepsize-scaled residual of the current
block and its one-block proximal-gradient update. -/
def block_partial_gradient_mapping
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (M : Set.Ioi (0 : ℝ)) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) : Ei i :=
  (M : ℝ) •
    (x i - block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex M i x)

/-- Evaluating the block partial gradient mapping gives the stepsize-scaled residual
`M • (x_i - T_M^i(x))`. -/
@[simp] theorem block_partial_gradient_mapping_def
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (M : Set.Ioi (0 : ℝ)) (x : (i : ι) → Ei i) (i : ι) [ProperSpace (Ei i)] :
    block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex M i x =
      (M : ℝ) •
        (x i -
          block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex M i x) :=
  rfl

/-- The one-block proximal-gradient update is the unique point of the corresponding
scaled proximal singleton. -/
theorem block_partial_prox_grad_point_eq_singleton
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (M : Set.Ioi (0 : ℝ)) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) :
    prox[((((⟨1 / (M : ℝ), by exact one_div_pos.mpr (show 0 < (M : ℝ) from M.2)⟩ : Set.Ioi (0 : ℝ)) : EReal) • g i))]
      (x i - (1 / M : ℝ) • block_gradient i x) =
        {block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex M i x} := by
  let hscaled :=
    scaled_function_proper_closed_convex_of_pos
      (g i) (hg_proper i) (hg_closed i) (hg_convex i)
      ⟨1 / (M : ℝ), by exact one_div_pos.mpr (show 0 < (M : ℝ) from M.2)⟩
  simpa [block_partial_prox_grad_point, hscaled] using
    (Classical.choose_spec <|
      prox_eq_singleton_of_proper_closed_convex
        ((((⟨1 / (M : ℝ), by exact one_div_pos.mpr (show 0 < (M : ℝ) from M.2)⟩ : Set.Ioi (0 : ℝ)) : EReal) • g i))
        hscaled.1
        hscaled.2.1
        hscaled.2.2
        (x i - (1 / M : ℝ) • block_gradient i x))

end

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]

/-- A block proximal-gradient problem satisfies the blockwise penalty
assumptions, the domain-compatibility and optimizer data, and the one-block gradient/Lipschitz
clauses determined by the explicit block constants `L_i`. -/
class IsBlockProximalGradientProblem
    (f : ((i : ι) → Ei i) → EReal) (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (XStar : Set ((i : ι) → Ei i)) (FOpt : ℝ)
    (Li : (i : ι) → Set.Ioi (0 : ℝ)) : Prop where
  f_ne_bot (x) : f x ≠ ⊥
  block_g_proper (i) : IsProperExtendedRealFunction (g i)
  block_g_closed (i) : LowerSemicontinuous (g i)
  block_g_convex (i) : is_convex_function (g i)
  f_closed : LowerSemicontinuous f
  g_effective_domain_subset_interior_f_effective_domain :
    effective_domain (separableSum g) ⊆ interior (effective_domain f)
  optimal_set_eq :
    XStar =
      unconstrained_problem_solutions
        (f + separableSum g)
  optimal_set_nonempty : XStar.Nonempty
  optimal_value_isGLB :
    IsGLB
      (Set.range (f + separableSum g))
      (FOpt : EReal)
  block_partial_gradient_spec
      (i : ι) {x : (i : ι) → Ei i}
      (hx : x ∈ interior (effective_domain f)) :
      HasFDerivAt (block_coordinate_slice f x i)
        (InnerProductSpace.toDualMap ℝ (Ei i) (block_gradient i x)) 0
  block_partial_gradient_lipschitz
      (i : ι) {x : (i : ι) → Ei i} {d : Ei i}
      (hx : x ∈ interior (effective_domain f))
      (hxd : block_coordinate_update x i d ∈ interior (effective_domain f)) :
      ‖block_gradient i x - block_gradient i (block_coordinate_update x i d)‖ ≤
        (Li i : ℝ) * ‖d‖

/-- The smooth block proximal-gradient assumptions require that each
block penalty `g_i : E_i → (-∞, ∞]` is proper, closed, and convex; the smooth term
`f : (Π i, E_i) → (-∞, ∞]` never takes the value `-∞`, is closed with convex effective domain,
the effective domain of `x ↦ ∑ i, g_i(x_i)` lies in the interior of the effective domain of `f`,
and `x ↦ (f x).toReal` is differentiable and `L_f`-smooth on that interior, so these clauses imply
that `f` is proper; for each block index `i`, the chosen block gradient map
`block_gradient i x = ∇_i f(x)` is the gradient of the one-block slice
`d ↦ f(block_coordinate_update x i d)` at `d = 0` and is `L_i`-Lipschitz along the `i`-th block direction;
and `XStar = X^*` is the nonempty optimal set of the composite objective with optimal value
`FOpt = F_opt`. -/
class BlockProximalGradientAssumptions
    (f : ((i : ι) → Ei i) → EReal) (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (XStar : Set ((i : ι) → Ei i)) (FOpt : ℝ)
    (Lf : NNReal) (Li : (i : ι) → Set.Ioi (0 : ℝ)) : Prop
    extends IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li where
  f_effective_domain_convex : Convex ℝ (effective_domain f)
  f_toReal_smooth_on_interior_effective_domain :
    is_l_smooth_on (fun x ↦ (f x).toReal) (interior (effective_domain f)) Lf

/-- Smooth block proximal-gradient assumptions imply the block proximal-gradient problem laws. -/
instance instIsBlockProximalGradientProblemOfBlockProximalGradientAssumptions
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li :=
  h.toIsBlockProximalGradientProblem

namespace IsBlockProximalGradientProblem

/-- The canonical one-block proximal-gradient update attached to a block proximal-gradient problem.
-/
abbrev prox_point
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : Set.Ioi (0 : ℝ)) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) : Ei i :=
  block_partial_prox_grad_point
    g
    block_gradient
    h.block_g_proper
    h.block_g_closed
    h.block_g_convex
    M
    i
    x

/-- The canonical one-block partial gradient mapping attached to a block proximal-gradient problem.
-/
abbrev gradient_mapping
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : Set.Ioi (0 : ℝ)) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) : Ei i :=
  block_partial_gradient_mapping
    g
    block_gradient
    h.block_g_proper
    h.block_g_closed
    h.block_g_convex
    M
    i
    x

/-- Evaluating the problem-level one-block residual map gives the textbook formula
`M • (x_i - T_M^i(x))`. -/
@[simp] theorem gradient_mapping_def
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : Set.Ioi (0 : ℝ)) (x : (i : ι) → Ei i) (i : ι) [ProperSpace (Ei i)] :
    h.gradient_mapping M i x = (M : ℝ) • (x i - h.prox_point M i x) :=
  rfl

/-- The one-block proximal set is the singleton containing the specified block proximal point. -/
theorem prox_point_eq_singleton
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : Set.Ioi (0 : ℝ)) (i : ι) [ProperSpace (Ei i)] (x : (j : ι) → Ei j) :
    prox[((((⟨1 / (M : ℝ), by exact one_div_pos.mpr (show 0 < (M : ℝ) from M.2)⟩ : Set.Ioi (0 : ℝ)) : EReal) • g i))]
      (x i - (1 / M : ℝ) • block_gradient i x) =
        {h.prox_point M i x} := by
  simpa [IsBlockProximalGradientProblem.prox_point] using
    block_partial_prox_grad_point_eq_singleton
      g
      block_gradient
      h.block_g_proper
      h.block_g_closed
      h.block_g_convex
      M
      i
      x

/-- The problem-level one-block prox point lies in the effective domain of the selected block
penalty. -/
theorem prox_point_mem_effective_domain
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : Set.Ioi (0 : ℝ)) (i : ι) [ProperSpace (Ei i)] (x : (j : ι) → Ei j) :
    h.prox_point M i x ∈ effective_domain (g i) := by
  let invM : Set.Ioi (0 : ℝ) := ⟨1 / (M : ℝ), by exact one_div_pos.mpr (show 0 < (M : ℝ) from M.2)⟩
  have hscaled := scaled_function_proper_closed_convex_of_pos
    (g i) (h.block_g_proper i) (h.block_g_closed i) (h.block_g_convex i) invM
  have hmem : h.prox_point M i x ∈
      prox[((invM : EReal) • g i)] (x i - (1 / (M : ℝ)) • block_gradient i x) := by
    rw [show prox[((invM : EReal) • g i)]
        (x i - (1 / (M : ℝ)) • block_gradient i x) = {h.prox_point M i x} from
      h.prox_point_eq_singleton M i x]
    exact Set.mem_singleton _
  have hfinite := proximal_point_mem_effective_domain
    ((invM : EReal) • g i) hscaled.1
    (x i - (1 / (M : ℝ)) • block_gradient i x) hmem
  apply mem_effective_domain.mpr
  apply lt_top_iff_ne_top.mpr
  intro htop
  have hlt := mem_effective_domain.mp hfinite
  simpa [Pi.smul_apply, smul_eq_mul, htop, EReal.coe_mul_top_of_pos invM.2] using hlt

/-- Replacing one block by the problem-level prox point preserves the effective domain of the
block-separable regularizer. -/
theorem block_coordinate_update_prox_point_mem_effective_domain
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : Set.Ioi (0 : ℝ)) (x : effective_domain (separableSum g)) (i : ι) [ProperSpace (Ei i)] :
    let x' : (j : ι) → Ei j := x.1
    block_coordinate_update x' i (h.prox_point M i x' - x' i) ∈
      effective_domain (separableSum g) := by
  let x' : (j : ι) → Ei j := x.1
  let xPlus : (j : ι) → Ei j :=
    block_coordinate_update x' i (h.prox_point M i x' - x' i)
  have hx_top : ∀ j, g j (x' j) < ⊤ := by
    intro j
    exact
      mem_effective_domain.mp
        (block_mem_effective_domain_of_mem_separableSum_effective_domain g h.block_g_proper x.2 j)
  have hxPlus_top : ∀ j, g j (xPlus j) < ⊤ := by
    intro j
    by_cases hji : j = i
    · subst j
      have hi_mem : h.prox_point M i x' ∈ effective_domain (g i) :=
        h.prox_point_mem_effective_domain M i x'
      simpa [xPlus, block_coordinate_update] using mem_effective_domain.mp hi_mem
    · simpa [xPlus, block_coordinate_update, hji] using hx_top j
  rw [mem_effective_domain, separableSum_apply]
  exact ereal_sum_lt_top Finset.univ (fun j ↦ g j (xPlus j)) (fun j _ ↦ hxPlus_top j)

/-- Under blockwise completeness, the primitive Fréchet-derivative specification recovers the
usual gradient formulation for the one-block slice. -/

theorem block_partial_gradient_hasGradientAt
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (i : ι) [CompleteSpace (Ei i)] {x : (i : ι) → Ei i}
    (hx : x ∈ interior (effective_domain f)) :
    HasGradientAt (block_coordinate_slice f x i) (block_gradient i x) 0 := by

  rw [hasGradientAt_iff_hasFDerivAt]
  simpa using h.block_partial_gradient_spec i hx

/-- The blockwise properness assumptions and the domain-compatibility clause force
`effective_domain f` to be nonempty. -/

theorem f_effective_domain_nonempty
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li) :
    (effective_domain f).Nonempty := by
  rcases (separableSum_proper g h.block_g_proper).effective_domain_nonempty with ⟨x, hx⟩

  exact ⟨x, interior_subset (h.g_effective_domain_subset_interior_f_effective_domain hx)⟩

/-- Under the block proximal-gradient assumptions, every point of the effective domain
of the block-separable regularizer lies in `interior (effective_domain f)`. -/
theorem mem_interior_effective_domain_of_mem_g_effective_domain
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    {x : (i : ι) → Ei i} (hx : x ∈ effective_domain (separableSum g)) :
    x ∈ interior (effective_domain f) :=
  h.g_effective_domain_subset_interior_f_effective_domain hx

/-- A point in the effective domain of the block-separable regularizer canonically determines a
point of `interior (effective_domain f)` under the block proximal-gradient assumptions. -/
def interior_effective_domain_point
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x : effective_domain (separableSum g)) : interior (effective_domain f) :=
  ⟨x, h.mem_interior_effective_domain_of_mem_g_effective_domain x.2⟩

/-- Coercing the canonical interior-domain point attached to
`x ∈ effective_domain (separableSum g)` recovers `x`. -/
@[simp] theorem interior_effective_domain_point_coe
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x : effective_domain (separableSum g)) :
    ((h.interior_effective_domain_point x : interior (effective_domain f)) :
        ((i : ι) → Ei i)) = x :=
  rfl

/-- The block proximal-gradient assumptions canonically provide properness of `f`. -/

theorem f_proper
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li) :
    IsProperExtendedRealFunction f := by
  refine ⟨h.f_ne_bot, h.f_effective_domain_nonempty⟩

/-- The smooth term of a block proximal-gradient problem is proper. -/
instance instIsProperExtendedRealFunctionOfIsBlockProximalGradientProblem
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li) :
    IsProperExtendedRealFunction f :=
  h.f_proper

end IsBlockProximalGradientProblem

namespace BlockProximalGradientAssumptions

/-- Smooth block proximal-gradient assumptions imply the composite smooth minimization laws
for the aggregate regularizer
`x ↦ ∑ i, g_i(x_i)`. -/

theorem toIsCompositeSmoothMinimizationProblem
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    IsCompositeSmoothMinimizationProblem
      f (separableSum g) XStar FOpt Lf := by

  refine
    { f_ne_bot := h.f_ne_bot
      g_proper := separableSum_proper g h.block_g_proper
      f_closed := h.f_closed
      g_closed := separableSum_closed g h.block_g_closed
      g_convex := separableSum_convex g h.block_g_proper h.block_g_convex
      f_effective_domain_convex := h.f_effective_domain_convex
      g_effective_domain_subset_interior_f_effective_domain :=
        h.g_effective_domain_subset_interior_f_effective_domain
      f_toReal_smooth_on_interior_effective_domain :=
        h.f_toReal_smooth_on_interior_effective_domain
      optimal_set_eq := h.optimal_set_eq
      optimal_set_nonempty := h.optimal_set_nonempty
      optimal_value_isGLB := h.optimal_value_isGLB }

/-- The induced aggregate regularizer `x ↦ ∑ i, g_i(x_i)` is proper. -/
theorem separableSum_proper
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    IsProperExtendedRealFunction (separableSum g) :=
  (toIsCompositeSmoothMinimizationProblem h).g_proper

/-- The aggregate regularizer `separableSum g` is proper under the block proximal-gradient assumptions.
-/
instance instProperSeparableSum
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    IsProperExtendedRealFunction (separableSum g) :=
  h.separableSum_proper

/-- The induced aggregate regularizer `x ↦ ∑ i, g_i(x_i)` is lower semicontinuous. -/
theorem separableSum_closed
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    LowerSemicontinuous (separableSum g) :=
  (toIsCompositeSmoothMinimizationProblem h).g_closed

/-- The aggregate regularizer `separableSum g` is lower semicontinuous under the block proximal-gradient
assumptions. -/
instance instFactLowerSemicontinuousSeparableSum
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    Fact (LowerSemicontinuous (separableSum g)) :=
  ⟨h.separableSum_closed⟩

/-- The induced aggregate regularizer `x ↦ ∑ i, g_i(x_i)` is convex. -/
theorem separableSum_convex
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    is_convex_function (separableSum g) :=
  (toIsCompositeSmoothMinimizationProblem h).g_convex

/-- The aggregate regularizer `separableSum g` is convex under the block proximal-gradient assumptions.
-/
instance instFactIsConvexFunctionSeparableSumOfBlockProximalGradientAssumptions
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    Fact (is_convex_function (separableSum g)) :=
  ⟨h.separableSum_convex⟩

/-- The aggregate `PiLp` regularizer `x ↦ ∑ i, g_i(x_i)` is proper under the block proximal-gradient
assumptions. -/
theorem piLp_separableSum_proper
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    IsProperExtendedRealFunction (PiLp.separableSum g) := by
  let e := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei
  refine ⟨fun z ↦ h.separableSum_proper.ne_bot (e z), ?_⟩
  rcases h.separableSum_proper.effective_domain_nonempty with ⟨z, hz⟩
  refine ⟨e.symm z, ?_⟩
  simpa [PiLp.separableSum, e, mem_effective_domain] using hz

/-- The aggregate `PiLp` regularizer `x ↦ ∑ i, g_i(x_i)` is lower semicontinuous under the
block proximal-gradient assumptions. -/
theorem piLp_separableSum_closed
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    Fact (LowerSemicontinuous (PiLp.separableSum g)) := by
  exact ⟨h.separableSum_closed.comp
    (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).continuous⟩

/-- The aggregate `PiLp` regularizer `x ↦ ∑ i, g_i(x_i)` is convex under the block proximal-gradient
assumptions. -/
theorem piLp_separableSum_convex
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    Fact (is_convex_function (PiLp.separableSum g)) := by
  let e := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei
  exact ⟨by simpa [PiLp.separableSum, e] using
    is_convex_function_precompose_linearMap_add h.separableSum_convex e.toLinearMap 0⟩

/-- The aggregate proximal-gradient operator evaluates the canonical proximal-gradient operator
with the separable penalty on the finite L² product. -/
abbrev aggregate_prox_grad_operator
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    [ProperSpace (PiLp 2 Ei)]
    (h : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (L : Set.Ioi (0 : ℝ)) : PiLp 2 Ei → PiLp 2 Ei :=
  -- Local instance justification (proof-local temporary data): h.piLp_separableSum_proper supplies
  -- IsProperExtendedRealFunction (PiLp.separableSum g) required by prox_gradient_operator.
  let _ : IsProperExtendedRealFunction (PiLp.separableSum g) := h.piLp_separableSum_proper
  -- Local instance justification (proof-local temporary data): h.piLp_separableSum_closed supplies
  -- Fact (LowerSemicontinuous (PiLp.separableSum g)) required by prox_gradient_operator.
  let _ : Fact (LowerSemicontinuous (PiLp.separableSum g)) := h.piLp_separableSum_closed
  -- Local instance justification (proof-local temporary data): h.piLp_separableSum_convex supplies
  -- Fact (is_convex_function (PiLp.separableSum g)) required by prox_gradient_operator.
  let _ : Fact (is_convex_function (PiLp.separableSum g)) := h.piLp_separableSum_convex
  prox_gradient_operator (fun z ↦ (f z).toReal) (PiLp.separableSum g) L

/-- The aggregate gradient mapping is the curvature-scaled residual of the aggregate
proximal-gradient operator. -/
abbrev aggregate_gradient_mapping
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    [ProperSpace (PiLp 2 Ei)]
    (h : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (L : Set.Ioi (0 : ℝ)) : PiLp 2 Ei → PiLp 2 Ei :=
  fun z ↦ (L : ℝ) • (z - h.aggregate_prox_grad_operator L z)

/-- The smoothness assumptions imply differentiability
of `x ↦ (f x).toReal` on `interior (effective_domain f)`. -/

theorem f_toReal_differentiableOn_interior_effective_domain
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    DifferentiableOn ℝ (fun x ↦ (f x).toReal) (interior (effective_domain f)) := by
  intro x hx

  have hsmooth :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf :=
    (toIsCompositeSmoothMinimizationProblem h).f_toReal_smooth_on_interior_effective_domain
  exact (hsmooth.1 x hx).differentiableWithinAt

end BlockProximalGradientAssumptions

end
