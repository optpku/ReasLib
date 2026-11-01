import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_37
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Definition_11_14
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap11.Definition_11_4
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Kernel.IndepFun
import Mathlib.Probability.Notation
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe u v

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal BigOperators Gradient

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, NormedSpace ℝ (Ei i)]

/- The realized block-index history `ξ_{k-1}` encoded as the first `k` sampled indices. -/
section

variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
variable {sampled_block : ℕ → Ω → ι}

/- Helper for Definition 11.14: reindexing a tuple over `Finset.range n` gives the canonical
history type `Fin n → ι`. -/
section

omit [IsProbabilityMeasure μ] [DiscreteMeasurableSpace ι]

/- Helper for Definition 11.14: the finite history `ξ_{n-1}` is independent of the current sampled
block `i_n`. -/
end

/- Helper for Definition 11.14: integrating a real function against the uniform marginal law of
`sampled_block n` yields the arithmetic average over the finite block set. -/
section

omit [DiscreteMeasurableSpace ι]

/- The finite sampled-block history up to time `n - 1` is independent of the current sampled
block `i_n`, so their joint law splits as a product measure. -/
end

/- Averaging over the current sampled block after freezing the finite history `ξ_{n-1}` gives the
uniform block average from the source proof. -/
end

variable [Fintype ι]



open scoped RBPG

-- Proof sketch: rewrite the Chapter 11 notation `‖x‖_[L]` to the Chapter 1 owner
-- `compositeWeightedL2Norm`, then apply `compositeWeightedL2Norm_def`.
/- The weighted block norm has the textbook formula `√(∑ i, L_i ‖x_i‖²)`. -/
end

section

variable {ι : Type u} {Ei : ι → Type v}
variable [Fintype ι]
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [∀ i, ProperSpace (Ei i)]

variable {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
variable {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
variable {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
variable {Li : (i : ι) → PosReal}

/- Definition 11.14: besides the realized block history `ξ_{k-1}` and the weighted norms
`‖·‖_[L]`, `‖·‖_[L,*]`, the randomized block proximal-gradient method uses the coordinatewise
randomized block gradient mapping `source0_Gtilde[h] x`, the Lean surface for the textbook tilde-`G`
mapping at `x`,
whose `i`-th block is `G^i_{L_i}(x)`.

Canonical owner recall:
- the one-block residual owner is `IsBlockProximalGradientProblem.source0_gradient_mapping` from
  `Definition_11_4`;
- the source-facing randomized mapping is the coordinatewise packaging
  `fun i ↦ h.source0_gradient_mapping (Li i) i x`.

This file records the history and norm surfaces directly, and exposes the `Gtilde` packaging as a
source-facing bridge to that Chapter 11 owner rather than a second root owner. -/

/- Definition 11.14: the randomized block gradient mapping packages the block residuals
`G^i_{L_i}(x)` into a single block vector. -/
abbrev source0_randomized_block_gradient_mapping
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x : (i : ι) → Ei i) : (i : ι) → Ei i :=
  fun i ↦ IsBlockProximalGradientProblem.source0_gradient_mapping h (Li i) i x

/- Lean notation `source0_Gtilde[h] x` for the textbook randomized block gradient mapping with tilde-`G`
at `x`, attached to a Chapter 11 block-problem owner. -/
set_option quotPrecheck false in
scoped[RBPG] notation:max "source0_Gtilde[" h "]" =>
  source0_randomized_block_gradient_mapping h

/- Direct-application form of the Chapter 11 notation `source0_Gtilde[h] x`. -/
set_option quotPrecheck false in
scoped[RBPG] notation:max "source0_Gtilde[" h "]" x:arg =>
  source0_randomized_block_gradient_mapping h x

open scoped RBPG

/- Evaluating the randomized block gradient mapping at block `i` recovers the one-block residual
`G^i_{L_i}(x)`. -/
@[simp] theorem source0_randomized_block_gradient_mapping_apply
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x : (i : ι) → Ei i) (i : ι) :
    (source0_randomized_block_gradient_mapping h x) i = IsBlockProximalGradientProblem.source0_gradient_mapping h (Li i) i x := rfl

/- Evaluating `source0_Gtilde[h] x` at block `i` gives the stepsize-scaled residual
`L_i • (x_i - T^i_{L_i}(x))`. -/
@[simp] theorem source0_randomized_block_gradient_mapping_apply_def
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x : (i : ι) → Ei i) (i : ι) :
    (source0_randomized_block_gradient_mapping h x) i = (Li i : ℝ) • (x i - h.source0_prox_point (Li i) i x) := by
  change IsBlockProximalGradientProblem.source0_gradient_mapping h (Li i) i x = (Li i : ℝ) • (x i - h.source0_prox_point (Li i) i x)
  exact IsBlockProximalGradientProblem.source0_gradient_mapping_def h (Li i) x i

end
