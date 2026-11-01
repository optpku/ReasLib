import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_6
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_5
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Lemma_11_1
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap11.Definition_11_4
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap11.Theorem_11_2
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe u v

open scoped Gradient

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)]
variable [∀ i, InnerProductSpace ℝ (Ei i)]

variable {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
variable {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
variable {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
variable {Lf : NNReal} {Li : (i : ι) → PosReal}

/- Lemma 11.1 is `source-facing`: it compares the aggregate Chapter 10 proximal-gradient owners
for the block-separable regularizer with the Chapter 11 one-block operators. The aggregate side
should therefore use the canonical finite-product owner `PiLp 2 Ei` together with
`PiLp.separableSum`, while the Chapter 11 block maps remain the `bridge/view` layer on raw block
tuples through `hproblem.toIsBlockProximalGradientProblem`. The primitive data are the block
assumptions `hproblem`; properness, lower semicontinuity, and convexity of the aggregate
regularizer on `PiLp 2 Ei` are derived locally rather than exposed as public theorem arguments. -/

namespace BlockProximalGradientAssumptions

variable [hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li]

local instance source0_aggregateDecidableEq : DecidableEq ι := Classical.decEq ι

local notation "hcore" => hproblem.toIsBlockProximalGradientProblem
local notation "toPiLp" =>
  ContinuousLinearEquiv.symm (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei)

/- Helper for Lemma 11.1: composing the ambient `PiLp` dual functional with the canonical
singleton block insertion recovers the block dual functional on the chosen coordinate. -/
theorem source0_prox_grad_operator_eq_block_partial_prox_grad_point_apply
    [∀ i, ProperSpace (Ei i)] [ProperSpace (PiLp 2 Ei)]
    (L : PosReal)
    (x : ((i : ι) → Ei i))
    (hx : x ∈ interior (effective_domain f))
    (i : ι) :
    hproblem.aggregate_prox_grad_operator L (WithLp.toLp 2 x) i =
      source0_T[L; hcore] x i := by
  let μ : PosReal := 1 / L
  let μE : EReal := (μ : EReal)
  let z : PiLp 2 Ei :=
    WithLp.toLp 2 x - (1 / L : ℝ) • WithLp.toLp 2 (fun j ↦ block_gradient j x)
  letI : IsProperExtendedRealFunction (PiLp.separableSum g) := hproblem.piLp_separableSum_proper
  letI : Fact (LowerSemicontinuous (PiLp.separableSum g)) := hproblem.piLp_separableSum_closed
  letI : Fact (is_convex_function (PiLp.separableSum g)) := hproblem.piLp_separableSum_convex
  have hscaled :
      ∀ j, IsProperExtendedRealFunction (μE • g j) := by
    intro j
    exact
      (source0_scaled_function_proper_closed_convex_of_pos
        (g j)
        (hproblem.block_g_proper j)
        (hproblem.block_g_closed j)
        (hproblem.block_g_convex j)
        (1 / L)).1
  have hambientGrad :
      ∇ (fun z : PiLp 2 Ei ↦ (f z).toReal) (WithLp.toLp 2 x) =
        WithLp.toLp 2 (fun j ↦ block_gradient j x) :=
    (ambientHasGradientAt_blockGradient hproblem x hx).gradient
  have hsingleton :
      prox[(μE • PiLp.separableSum g)] z =
        {hproblem.aggregate_prox_grad_operator L (WithLp.toLp 2 x)} := by
    -- Route correction: first identify the aggregate Chapter 10 forward point, then use the
    -- singleton characterization of the prox-gradient operator once.
    simpa [μ, μE, z, BlockProximalGradientAssumptions.aggregate_prox_grad_operator,
      proximal_gradient_step, interior_effective_domain_point_of_real, hambientGrad] using
      (prox_grad_operator_eq_singleton
        ((fun z : PiLp 2 Ei ↦ (f z).toReal).toEReal)
        (PiLp.separableSum g)
        L
        (interior_effective_domain_point_of_real
          (fun z : PiLp 2 Ei ↦ (f z).toReal)
          (WithLp.toLp 2 x)))
  have hmemAggregate :
      hproblem.aggregate_prox_grad_operator L (WithLp.toLp 2 x) ∈ prox[(μE • PiLp.separableSum g)] z := by
    rw [hsingleton]
    simp
  have hmemCoordinatewise :
      ∀ j,
        hproblem.aggregate_prox_grad_operator L (WithLp.toLp 2 x) j ∈
          prox[μE • g j] (x j - (1 / L : ℝ) • block_gradient j x) := by
    -- Split the aggregate proximal membership into the coordinatewise Chapter 6 conditions.
    have hmemRewritten :
        hproblem.aggregate_prox_grad_operator L (WithLp.toLp 2 x) ∈
          prox[PiLp.separableSum (fun j ↦ μE • g j)] z := by
      simpa [μE, scaled_piLp_separableSum_eq_coordinatewise (g := g) μ] using hmemAggregate
    have hcoords :=
      (mem_prox_separableSum_iff (f := fun j ↦ μE • g j) hscaled
        (x := z)
        (y := hproblem.aggregate_prox_grad_operator L (WithLp.toLp 2 x))).1
        hmemRewritten
    intro j
    simpa [z, μ] using hcoords j
  have hi_singleton :
      prox[μE • g i] (x i - (1 / L : ℝ) • block_gradient i x) =
        {source0_T[L; hcore] x i} := by
    simpa [μ, μE] using IsBlockProximalGradientProblem.source0_prox_point_eq_singleton hcore L i x
  have hi_mem := hmemCoordinatewise i
  rw [hi_singleton] at hi_mem
  simpa using hi_mem

/- Applying the aggregate Chapter 10 gradient mapping on the canonical `PiLp 2 Ei` owner and
reading the `i`-th coordinate recovers the Chapter 11 block residual `G_L^i(x)`. -/
theorem source0_gradient_mapping_eq_block_partial_gradient_mapping_apply
    [∀ i, ProperSpace (Ei i)] [ProperSpace (PiLp 2 Ei)]
    (L : PosReal)
    (x : ((i : ι) → Ei i))
    (hx : x ∈ interior (effective_domain f))
    (i : ι) :
    hproblem.aggregate_gradient_mapping L (WithLp.toLp 2 x) i =
      source0_G[L; hcore] x i := by
  -- Expand both gradient mappings as the stepsize-scaled residual of the current point and prox
  -- point, then substitute the coordinatewise prox-point bridge.
  calc
    hproblem.aggregate_gradient_mapping L (WithLp.toLp 2 x) i =
        ((L : ℝ) •
          ((WithLp.toLp 2 x) -
            hproblem.aggregate_prox_grad_operator L (WithLp.toLp 2 x))) i := by
          rfl
    _ = (L : ℝ) • (x i - hproblem.aggregate_prox_grad_operator L (WithLp.toLp 2 x) i) := by
          simp
    _ = (L : ℝ) • (x i - source0_T[L; hcore] x i) := by
          rw [source0_prox_grad_operator_eq_block_partial_prox_grad_point_apply
            L
            x
            hx
            i]
    _ = source0_G[L; hcore] x i := by
          rw [IsBlockProximalGradientProblem.source0_gradient_mapping_def hcore]

/- Lemma 11.1 (1): on the canonical `PiLp 2 Ei` aggregate owner, the full Chapter 10
prox-gradient update for `PiLp.separableSum g` is the `PiLp` block vector whose coordinates are
the Chapter 11 one-block prox points `T_L^i(x)`. -/
theorem source0_prox_grad_operator_eq_block_partial_prox_grad_point_tuple
    [∀ i, ProperSpace (Ei i)] [ProperSpace (PiLp 2 Ei)]
    (L : PosReal)
    (x : ((i : ι) → Ei i))
    (hx : x ∈ interior (effective_domain f)) :
    hproblem.aggregate_prox_grad_operator L (WithLp.toLp 2 x) =
      WithLp.toLp 2 (fun i ↦ source0_T[L; hcore] x i) := by
  -- The tuple identity is exactly the coordinatewise prox-point bridge on every block.
  ext i
  simpa using source0_prox_grad_operator_eq_block_partial_prox_grad_point_apply
    L
    x
    hx
    i

/- Lemma 11.1 (2): on the canonical `PiLp 2 Ei` aggregate owner, the full Chapter 10 gradient
mapping for `PiLp.separableSum g` is the `PiLp` block vector whose coordinates are the Chapter 11
block residuals `G_L^i(x)`. -/
theorem source0_gradient_mapping_eq_block_partial_gradient_mapping_tuple
    [∀ i, ProperSpace (Ei i)] [ProperSpace (PiLp 2 Ei)]
    (L : PosReal)
    (x : ((i : ι) → Ei i))
    (hx : x ∈ interior (effective_domain f)) :
    hproblem.aggregate_gradient_mapping L (WithLp.toLp 2 x) =
      WithLp.toLp 2 (fun i ↦ source0_G[L; hcore] x i) := by
  -- The tuple identity is exactly the coordinatewise residual bridge on every block.
  ext i
  simpa using source0_gradient_mapping_eq_block_partial_gradient_mapping_apply
    L
    x
    hx
    i

end BlockProximalGradientAssumptions

end
