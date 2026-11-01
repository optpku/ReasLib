import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_2
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_10
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_3
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_6
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_3
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_5
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Definition_11_4
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap06.Theorem_6_30
import ReasLib.Algebra.Group.BlockUpdate
import ReasLib.Analysis.Convex.SeparableSum
import ReasLib.Optimization.Algorithms.ProximalGradient.Block
import ReasLib.MergeRecovery.PrivateAccess
import ReasLib.Topology.Semicontinuity.EReal

noncomputable section

universe u v

open scoped BigOperators Gradient

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}

/- A finite value of the block-separable regularizer forces each coordinate penalty to be finite.
-/
end

-- DIAGNOSTIC_BOUNDARY
section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, TopologicalSpace (Ei i)]

/- Helper for Definition 11.4: composing a block penalty with the coordinate projection preserves
lower semicontinuity. -/
lemma coordinate_eval_lowerSemicontinuous
    (g : (i : ι) → Ei i → EReal) (i : ι)
    (hg : LowerSemicontinuous (g i)) :
    LowerSemicontinuous (fun x : ((j : ι) → Ei j) ↦ g i (x i)) := by
  -- Pull back lower semicontinuity along the continuous coordinate projection.
  simpa [Function.comp] using hg.comp (continuous_apply i)

end

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, TopologicalSpace (Ei i)]

/- Helper for Definition 11.4: a finite sum of `EReal`-valued lower semicontinuous functions is
lower semicontinuous. -/
end

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, AddCommMonoid (Ei i)] [∀ i, Module ℝ (Ei i)]

/- The block-separable regularizer `x ↦ ∑ i, g_i(x_i)` is convex when every block penalty `g_i`
is proper and convex. -/
end

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, Zero (Ei i)]

/- The canonical dependent-product block insertion map is the existing owner `Pi.single`; the
source-facing Chapter 11 surface uses the textbook notation `𝒰[i]`. -/
end

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, AddZeroClass (Ei i)]

local instance source0_blockDecidableEq : DecidableEq ι := Classical.decEq ι

/- Updating only the `i`-th block of `x` by the displacement `d`, equivalently `x + 𝒰[i] d`. -/
end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/- Positive scaling preserves properness, lower semicontinuity, and convexity. -/
end

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]

/- The one-block proximal-gradient update determined by the block partial gradient
`block_gradient i x`. -/
def source0_block_partial_prox_grad_point
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (M : PosReal) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) : Ei i :=
  let hg_scaled := scaled_function_pcc_of_pos
    (g i) (hg_proper i) (hg_closed i) (hg_convex i) (1 / M)
  Classical.choose <|
    prox_eq_singleton_of_proper_closed_convex
      ((((1 / M : PosReal) : EReal) • g i))
      hg_scaled.1
      hg_scaled.2.1
      hg_scaled.2.2
      (x i - (1 / M : ℝ) • block_gradient i x)

/- The block partial gradient mapping `G^i_M(x)` is the stepsize-scaled residual of the current
block and its one-block proximal-gradient update. -/
def source0_block_partial_gradient_mapping
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (M : PosReal) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) : Ei i :=
  (M : ℝ) •
    (x i - source0_block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex M i x)

/- Textbook notation for the Chapter 11 one-block proximal-gradient update `T_M^i(x)`. -/
scoped[Gradient] notation3:max
    "source0_T[" M "; " g ", " block_gradient ", " hg_proper ", " hg_closed ", " hg_convex "]" =>
  fun x i ↦
    source0_block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex M i x

/- Direct-application form of the Chapter 11 notation `T_M^i(x)`. -/
scoped[Gradient] notation3:max
    "source0_T[" M "; " g ", " block_gradient ", " hg_proper ", " hg_closed ", " hg_convex "]" x:arg
      i:arg =>
  source0_block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex M i x

/- Textbook notation for the Chapter 11 block partial gradient mapping `G_M^i(x)`. -/
scoped[Gradient] notation3:max
    "source0_G[" M "; " g ", " block_gradient ", " hg_proper ", " hg_closed ", " hg_convex "]" =>
  fun x i ↦
    source0_block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex M i x

/- Direct-application form of the Chapter 11 notation `G_M^i(x)`. -/
scoped[Gradient] notation3:max
    "source0_G[" M "; " g ", " block_gradient ", " hg_proper ", " hg_closed ", " hg_convex "]" x:arg
      i:arg =>
  source0_block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex M i x

-- Proof sketch: unfold `block_partial_gradient_mapping`; the statement is exactly the defining
-- residual formula `M • (x_i - T_M^i(x))`.
/- Evaluating the block partial gradient mapping gives the stepsize-scaled residual
`M • (x_i - T_M^i(x))`. -/
@[simp] theorem source0_block_partial_gradient_mapping_def
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (M : PosReal) (x : (i : ι) → Ei i) (i : ι) [ProperSpace (Ei i)] :
    source0_block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex M i x =
      (M : ℝ) •
        (x i -
          source0_block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex M i x) :=
  rfl

/- The Chapter 11 one-block proximal-gradient update is the unique point of the corresponding
scaled proximal singleton. -/
theorem source0_block_partial_prox_grad_point_eq_singleton
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (M : PosReal) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) :
    prox[((((1 / M : PosReal) : EReal) • g i))]
      (x i - (1 / M : ℝ) • block_gradient i x) =
        {source0_block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex M i x} := by
  let hscaled :=
    scaled_function_pcc_of_pos
      (g i) (hg_proper i) (hg_closed i) (hg_convex i) (1 / M)
  simpa [source0_block_partial_prox_grad_point, hscaled] using
    (Classical.choose_spec <|
      prox_eq_singleton_of_proper_closed_convex
        ((((1 / M : PosReal) : EReal) • g i))
        hscaled.1
        hscaled.2.1
        hscaled.2.2
        (x i - (1 / M : ℝ) • block_gradient i x))

end

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]

/- The blockwise data common to Definitions 11.4 and 11.13 already form a reusable Chapter 11
`core/canonical` owner. The source-facing items then add only their genuinely extra hypotheses:
Definition 11.4 adds convexity of `effective_domain f` together with a global `L_f`-smoothness
bound, while Definition 11.13 adds convexity and mere differentiability of `f`. -/

/- The Chapter 11 core owner for block proximal-gradient problems packages the blockwise penalty
assumptions, the domain-compatibility and optimizer data, and the one-block gradient/Lipschitz
clauses determined by the explicit block constants `L_i`. -/
namespace IsBlockProximalGradientProblem

/- The canonical one-block proximal-gradient update attached to a Chapter 11 block problem owner.
-/
abbrev source0_prox_point
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : PosReal) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) : Ei i :=
  source0_block_partial_prox_grad_point
    g
    block_gradient
    h.block_g_proper
    h.block_g_closed
    h.block_g_convex
    M
    i
    x

/- The canonical one-block partial gradient mapping attached to a Chapter 11 block problem owner.
-/
abbrev source0_gradient_mapping
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : PosReal) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) : Ei i :=
  source0_block_partial_gradient_mapping
    g
    block_gradient
    h.block_g_proper
    h.block_g_closed
    h.block_g_convex
    M
    i
    x

/- Evaluating the owner-level one-block residual map gives the textbook formula
`M • (x_i - T_M^i(x))`. -/
@[simp] theorem source0_gradient_mapping_def
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : PosReal) (x : (i : ι) → Ei i) (i : ι) [ProperSpace (Ei i)] :
    h.source0_gradient_mapping M i x = (M : ℝ) • (x i - h.source0_prox_point M i x) :=
  rfl

/- The owner-level one-block prox point lies in the effective domain of the selected block
penalty. -/
theorem source0_prox_point_eq_singleton
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : PosReal) (i : ι) [ProperSpace (Ei i)] (x : (j : ι) → Ei j) :
    prox[((((1 / M : PosReal) : EReal) • g i))]
      (x i - (1 / M : ℝ) • block_gradient i x) =
        {h.source0_prox_point M i x} := by
  simpa [IsBlockProximalGradientProblem.source0_prox_point] using
    source0_block_partial_prox_grad_point_eq_singleton
      g
      block_gradient
      h.block_g_proper
      h.block_g_closed
      h.block_g_convex
      M
      i
      x

/- The owner-level one-block prox point lies in the effective domain of the selected block
penalty. -/
theorem source0_prox_point_mem_effective_domain
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : PosReal) (i : ι) [ProperSpace (Ei i)] (x : (j : ι) → Ei j) :
    h.source0_prox_point M i x ∈ effective_domain (g i) := by
  rcases scaled_prox_singleton_support_of_proper_convex
      (f := g i)
      (μ := 1 / M)
      (h.block_g_proper i)
      (h.block_g_convex i)
      (x i - (1 / M : ℝ) • block_gradient i x)
      (h.source0_prox_point M i x)
      (h.prox_point_eq_singleton M i x) with
    ⟨hmem, _⟩
  simpa using hmem

/- Replacing one block by the owner-level prox point preserves the effective domain of the
block-separable regularizer. -/
theorem source0_block_coordinate_update_prox_point_mem_effective_domain
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : PosReal) (x : effective_domain (separableSum g)) (i : ι) [ProperSpace (Ei i)] :
    let x' : (j : ι) → Ei j := x.1
    block_coordinate_update x' i (h.source0_prox_point M i x' - x' i) ∈
      effective_domain (separableSum g) := by
  let x' : (j : ι) → Ei j := x.1
  let xPlus : (j : ι) → Ei j :=
    block_coordinate_update x' i (h.source0_prox_point M i x' - x' i)
  have hx_top : ∀ j, g j (x' j) < ⊤ := by
    intro j
    exact
      mem_effective_domain.mp
        (block_mem_effective_domain_of_mem_separableSum_effective_domain g h.block_g_proper x.2 j)
  have hxPlus_top : ∀ j, g j (xPlus j) < ⊤ := by
    intro j
    by_cases hji : j = i
    · subst j
      have hi_mem : h.source0_prox_point M i x' ∈ effective_domain (g i) :=
        h.prox_point_mem_effective_domain M i x'
      simpa [xPlus, block_coordinate_update] using mem_effective_domain.mp hi_mem
    · simpa [xPlus, block_coordinate_update, hji] using hx_top j
  rw [mem_effective_domain, separableSum_apply]
  exact ereal_sum_lt_top Finset.univ (fun j ↦ g j (xPlus j)) (fun j _ ↦ hxPlus_top j)

/- Textbook notation for the Chapter 11 one-block proximal-gradient update `T_M^i(x)` attached
to a block-problem owner. -/
set_option quotPrecheck false in
scoped[Gradient] notation:max "source0_T[" M "; " h "]" =>
  fun x i ↦ IsBlockProximalGradientProblem.source0_prox_point h M i x

/- Direct-application form of the Chapter 11 owner notation `T_M^i(x)`. -/
set_option quotPrecheck false in
scoped[Gradient] notation:max "source0_T[" M "; " h "]" x:arg i:arg =>
  IsBlockProximalGradientProblem.source0_prox_point h M i x

/- Textbook notation for the Chapter 11 block partial gradient mapping `G_M^i(x)` attached to a
block-problem owner. -/
set_option quotPrecheck false in
scoped[Gradient] notation:max "source0_G[" M "; " h "]" =>
  fun x i ↦ IsBlockProximalGradientProblem.source0_gradient_mapping h M i x

/- Direct-application form of the Chapter 11 owner notation `G_M^i(x)`. -/
set_option quotPrecheck false in
scoped[Gradient] notation:max "source0_G[" M "; " h "]" x:arg i:arg =>
  IsBlockProximalGradientProblem.source0_gradient_mapping h M i x

/- Under blockwise completeness, the primitive Fréchet-derivative specification recovers the
usual gradient formulation for the one-block slice. -/
-- Proof sketch: `HasGradientAt` is the Hilbert-space reformulation of `HasFDerivAt` through
-- `InnerProductSpace.toDualMap`, so the class field already provides the desired statement.
end IsBlockProximalGradientProblem

namespace BlockProximalGradientAssumptions

/- The source-facing block proximal-gradient assumptions canonically induce the Chapter 10
composite smooth minimization owner for the aggregate regularizer
`x ↦ ∑ i, g_i(x_i)`. -/
-- Proof sketch: populate the Chapter 10 owner field-by-field from the Chapter 11 blockwise
-- assumptions and the separable-sum bridge lemmas for properness, closedness, and convexity.
instance instIsProperExtendedRealFunctionSeparableSumOfBlockProximalGradientAssumptions
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → PosReal}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    IsProperExtendedRealFunction (separableSum g) :=
  h.separableSum_proper

/- The induced aggregate regularizer `x ↦ ∑ i, g_i(x_i)` is lower semicontinuous. -/
instance instFactLowerSemicontinuousSeparableSumOfBlockProximalGradientAssumptions
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → PosReal}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    Fact (LowerSemicontinuous (separableSum g)) :=
  ⟨h.separableSum_closed⟩

/- The induced aggregate regularizer `x ↦ ∑ i, g_i(x_i)` is convex. -/
end BlockProximalGradientAssumptions

end
