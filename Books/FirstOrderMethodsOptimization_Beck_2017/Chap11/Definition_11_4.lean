import ReasLib.Optimization.Algorithms.ProximalGradient.Block
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_3
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_5

noncomputable section

universe u v

open scoped BigOperators Gradient

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}

/- A finite value of the block-separable regularizer forces each coordinate penalty to be finite. -/
#check (_root_.block_mem_effective_domain_of_mem_separableSum_effective_domain :
  ∀ (g : (i : ι) → Ei i → EReal),
    (∀ i, IsProperExtendedRealFunction (g i)) →
    ∀ {x : (i : ι) → Ei i}, x ∈ effective_domain (separableSum g) →
      ∀ i : ι, x i ∈ effective_domain (g i))

end

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, Zero (Ei i)]

/- The canonical dependent-product block insertion map is the existing owner `Pi.single`; the
source-facing Chapter 11 surface uses the textbook notation `𝒰[i]`. -/
notation "𝒰[" i "]" => @Pi.single _ _ _ (Classical.decEq _) i

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- Positive scaling preserves properness, lower semicontinuity, and convexity. -/
lemma scaled_function_pcc_of_pos
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (lam : PosReal) :
    IsProperExtendedRealFunction (((lam : EReal) • f)) ∧
      LowerSemicontinuous (((lam : EReal) • f)) ∧
      is_convex_function (((lam : EReal) • f)) := by
  -- Reuse the canonical Chapter 6 scaling package instead of duplicating the epigraph argument.
  simpa using
    scaled_function_proper_closed_convex_of_pos f hf_proper hf_closed hf_convex lam

end

/-- Textbook notation for the Chapter 11 one-block proximal-gradient update `T_M^i(x)`. -/
scoped[Gradient] notation3:max
    "T[" M "; " g ", " block_gradient ", " hg_proper ", " hg_closed ", " hg_convex "]" =>
  fun x i ↦
    block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex M i x

/-- Direct-application form of the Chapter 11 notation `T_M^i(x)`. -/
scoped[Gradient] notation3:max
    "T[" M "; " g ", " block_gradient ", " hg_proper ", " hg_closed ", " hg_convex "]" x:arg
      i:arg =>
  block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex M i x

/-- Textbook notation for the Chapter 11 block partial gradient mapping `G_M^i(x)`. -/
scoped[Gradient] notation3:max
    "G[" M "; " g ", " block_gradient ", " hg_proper ", " hg_closed ", " hg_convex "]" =>
  fun x i ↦
    block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex M i x

/-- Direct-application form of the Chapter 11 notation `G_M^i(x)`. -/
scoped[Gradient] notation3:max
    "G[" M "; " g ", " block_gradient ", " hg_proper ", " hg_closed ", " hg_convex "]" x:arg
      i:arg =>
  block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex M i x

/- Textbook notation for the Chapter 11 one-block proximal-gradient update `T_M^i(x)` attached
to a block-problem owner. -/
set_option quotPrecheck false in
scoped[Gradient] notation:max "T[" M "; " h "]" =>
  fun x i ↦ IsBlockProximalGradientProblem.prox_point h M i x

/- Direct-application form of the Chapter 11 owner notation `T_M^i(x)`. -/
set_option quotPrecheck false in
scoped[Gradient] notation:max "T[" M "; " h "]" x:arg i:arg =>
  IsBlockProximalGradientProblem.prox_point h M i x

/- Textbook notation for the Chapter 11 block partial gradient mapping `G_M^i(x)` attached to a
block-problem owner. -/
set_option quotPrecheck false in
scoped[Gradient] notation:max "G[" M "; " h "]" =>
  fun x i ↦ IsBlockProximalGradientProblem.gradient_mapping h M i x

/- Direct-application form of the Chapter 11 owner notation `G_M^i(x)`. -/
set_option quotPrecheck false in
scoped[Gradient] notation:max "G[" M "; " h "]" x:arg i:arg =>
  IsBlockProximalGradientProblem.gradient_mapping h M i x

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]

/- Definition 11.4: each block penalty is proper, closed, and convex; the smooth term avoids
bottom, is closed with convex effective domain, and is globally smooth on its interior.
The penalty domain lies in that interior, the block derivatives and directional Lipschitz
bounds are specified, and the optimizer set is nonempty with the stated optimal value. -/
#check (_root_.BlockProximalGradientAssumptions :
  (((i : ι) → Ei i) → EReal) → ((i : ι) → Ei i → EReal) →
    ((i : ι) → ((j : ι) → Ei j) → Ei i) →
    Set ((i : ι) → Ei i) → ℝ → NNReal → ((i : ι) → PosReal) → Prop)

end
