import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_17
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_9
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_14
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_16
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_19
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_39
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_6
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_9
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_1
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap11.Definition_11_4
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.TransferInstance
import ReasLib.MergeRecovery.PrivateAccess

open scoped Gradient Pointwise
open InnerProductSpace (toDualMap)

noncomputable section

universe u v

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [hrawTupleFiniteDimensional : FiniteDimensional ℝ ((i : ι) → Ei i)]

local instance source0_rawTupleDecidableEq : DecidableEq ι := Classical.decEq ι
attribute [-instance] Pi.seminormedAddCommGroup Pi.normedAddCommGroup Pi.normedSpace
private abbrev source0_rawTupleFiniteDimensionalBase :
    FiniteDimensional ℝ ((i : ι) → Ei i) :=
  hrawTupleFiniteDimensional

/- Helper for Theorem 11.1: the canonical continuous linear equivalence from raw tuples to the
Euclidean `PiLp` product owner. -/
private def source0_rawToPiLp : ((i : ι) → Ei i) ≃L[ℝ] PiLp 2 Ei :=
  ContinuousLinearEquiv.symm (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei)

/- Helper for Theorem 11.1: transport the ambient raw tuple norm to the Euclidean `PiLp`
product norm so the Chapter 3 stationary-point owner matches the source's Euclidean geometry. -/
attribute [instance] rawTupleNormedAddCommGroup rawTupleNormedSpace rawTupleInnerProductSpace

/- Helper for Theorem 11.1: the assumed finite-dimensional raw tuple owner is compatible with
the transported Euclidean-product norm and inner product. -/
section Main

variable {f : ((i : ι) → Ei i) → EReal}
variable {g : (i : ι) → Ei i → EReal}
variable {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
variable {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ} {Lf : NNReal} {Li : (i : ι) → PosReal}

/- Helper for Theorem 11.1: the translated one-block update differs from the base point by the
singleton block insertion of the translated coordinate. -/
private lemma blockCoordinateUpdate_sub_eq_single
    (x : (i : ι) → Ei i) (j : ι) (d : Ei j) :
    block_coordinate_update x j d - x = Pi.single j d := by
  -- Compare coordinates directly: the updated block contributes `d`, all others vanish.
  ext i
  by_cases hij : i = j
  · subst i
    simp [block_coordinate_update]
  · simp [block_coordinate_update, hij]

/- Helper for Theorem 11.1: negating the Riesz functional is the same as taking the Riesz
functional of the negated vector. -/
private lemma BlockStationarity.raw_residual_eq_zero_iff
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (M : PosReal) (x : (i : ι) → Ei i) (i : ι) [ProperSpace (Ei i)] :
    source0_G[M; g, block_gradient, hg_proper, hg_closed, hg_convex] x i = 0 ↔
      -(block_gradient i x) ∈ innerProductSubdifferential (g i) (x i) := by
  have hM_pos : 0 < (1 / M : ℝ) := one_div_pos.mpr (PosReal.coe_pos M)
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt (PosReal.coe_pos M)
  have hscaled :=
    scaled_function_pcc_of_pos
      (g i)
      (hg_proper i)
      (hg_closed i)
      (hg_convex i)
      (1 / M)
  constructor
  · intro hG
    have hfixed : source0_T[M; g, block_gradient, hg_proper, hg_closed, hg_convex] x i = x i := by
      -- Expand the residual and cancel the positive stepsize.
      rw [source0_block_partial_gradient_mapping_def] at hG
      rcases smul_eq_zero.mp hG with hM | hsub
      · exact (hM_ne hM).elim
      · exact (sub_eq_zero.mp hsub).symm
    have hprox :
        prox[((((1 / M : PosReal) : EReal) • g i))]
          (x i - (1 / M : ℝ) • block_gradient i x) = {x i} := by
      -- The fixed-point form is exactly the singleton proximal characterization.
      calc
        prox[((((1 / M : PosReal) : EReal) • g i))]
            (x i - (1 / M : ℝ) • block_gradient i x) =
            {source0_T[M; g, block_gradient, hg_proper, hg_closed, hg_convex] x i} := by
              simpa using
                source0_block_partial_prox_grad_point_eq_singleton
                  g
                  block_gradient
                  hg_proper
                  hg_closed
                  hg_convex
                  M
                  i
                  x
        _ = {x i} := by rw [hfixed]
    have hsub_scaled :
        (InnerProductSpace.toDualMap ℝ (Ei i)
          (-(1 / M : ℝ) • block_gradient i x) : Module.Dual ℝ (Ei i)) ∈
          subdifferential ((((1 / M : PosReal) : EReal) • g i)) (x i) := by
      have hstrong :
          InnerProductSpace.toDualMap ℝ (Ei i)
              ((x i - (1 / M : ℝ) • block_gradient i x) - x i) ∈
            strongDualSubdifferential ((((1 / M : PosReal) : EReal) • g i)) (x i) :=
        (prox_eq_singleton_iff_toDualMap_sub_mem_strongDualSubdifferential
          ((((1 / M : PosReal) : EReal) • g i))
          hscaled.1
          hscaled.2.2
          (x i - (1 / M : ℝ) • block_gradient i x)
          (x i)).mp hprox
      -- Rewrite the forward-point displacement as the scaled negative block gradient.
      rw [mem_strongDualSubdifferential] at hstrong
      simpa [sub_eq_add_neg, smul_neg, neg_smul, add_assoc, add_left_comm, add_comm] using hstrong
    have hsub :
        (InnerProductSpace.toDualMap ℝ (Ei i) (-(block_gradient i x)) :
            Module.Dual ℝ (Ei i)) ∈
          subdifferential (g i) (x i) := by
      -- Remove the positive scaling factor on the block penalty.
      have htransport :=
        (mem_subdifferential_pos_real_mul_iff
          (g i)
          (1 / M : ℝ)
          hM_pos
          (x i)
          (InnerProductSpace.toDualMap ℝ (Ei i)
            (-(1 / M : ℝ) • block_gradient i x))).mp hsub_scaled
      simpa [smul_smul, one_div, hM_ne, inv_mul_cancel₀, smul_neg, neg_smul] using htransport
    rw [mem_innerProductSubdifferential_iff, mem_strongDualSubdifferential]
    simpa [smul_smul, one_div, hM_ne, inv_mul_cancel₀, smul_neg, neg_smul] using hsub
  · intro hsub
    rw [mem_innerProductSubdifferential_iff, mem_strongDualSubdifferential] at hsub
    have hsub_scaled :
        (InnerProductSpace.toDualMap ℝ (Ei i)
          (-(1 / M : ℝ) • block_gradient i x) : Module.Dual ℝ (Ei i)) ∈
          subdifferential ((((1 / M : PosReal) : EReal) • g i)) (x i) := by
      -- Push the unscaled block subgradient forward to the scaled penalty.
      refine
        (mem_subdifferential_pos_real_mul_iff
          (g i)
          (1 / M : ℝ)
          hM_pos
          (x i)
          (InnerProductSpace.toDualMap ℝ (Ei i)
            (-(1 / M : ℝ) • block_gradient i x))).mpr ?_
      simpa [smul_smul, one_div, hM_ne, inv_mul_cancel₀, smul_neg, neg_smul] using hsub
    have hprox :
        prox[((((1 / M : PosReal) : EReal) • g i))]
          (x i - (1 / M : ℝ) • block_gradient i x) = {x i} := by
      -- Rebuild the singleton proximal description from the scaled subgradient condition.
      refine
        (prox_eq_singleton_iff_toDualMap_sub_mem_strongDualSubdifferential
          ((((1 / M : PosReal) : EReal) • g i))
          hscaled.1
          hscaled.2.2
          (x i - (1 / M : ℝ) • block_gradient i x)
          (x i)).mpr ?_
      rw [mem_strongDualSubdifferential]
      simpa [sub_eq_add_neg, smul_neg, neg_smul, add_assoc, add_left_comm, add_comm] using hsub_scaled
    have hfixed : source0_T[M; g, block_gradient, hg_proper, hg_closed, hg_convex] x i = x i := by
      -- Equal singleton proximal sets have the same chosen point.
      apply Set.singleton_injective
      calc
        {source0_T[M; g, block_gradient, hg_proper, hg_closed, hg_convex] x i} =
            prox[((((1 / M : PosReal) : EReal) • g i))]
              (x i - (1 / M : ℝ) • block_gradient i x) := by
                symm
                simpa using
                  source0_block_partial_prox_grad_point_eq_singleton
                    g
                    block_gradient
                    hg_proper
                    hg_closed
                    hg_convex
                    M
                    i
                    x
        _ = {x i} := hprox
    -- Substitute the fixed-point identity back into the residual definition.
    rw [source0_block_partial_gradient_mapping_def, hfixed, sub_self, smul_zero]

/- Helper for Theorem 11.1: the owner-level Chapter 11 block residual vanishes exactly when the
negative block gradient lies in the Euclidean subdifferential of the corresponding penalty. -/
lemma BlockStationarity.source0_residual_eq_zero_iff
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ} {Li : (i : ι) → PosReal}
    (hproblem : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : PosReal) (x : (i : ι) → Ei i) (i : ι) [ProperSpace (Ei i)] :
    source0_G[M; hproblem] x i = 0 ↔
      -(block_gradient i x) ∈ innerProductSubdifferential (g i) (x i) := by
  exact
    BlockStationarity.raw_residual_eq_zero_iff
      (g := g)
      (block_gradient := block_gradient)
      hproblem.block_g_proper
      hproblem.block_g_closed
      hproblem.block_g_convex
      M
      x
      i

/- A block residual vanishes exactly when the negative block gradient belongs to the
Euclidean subdifferential of the block penalty. -/
@[deprecated BlockStationarity.source0_residual_eq_zero_iff (since := "2026-10-20")]
alias source0_blockResidual_eq_zero_iff_negativeBlockGradient_memEuclideanSubdifferential :=
  BlockStationarity.source0_residual_eq_zero_iff

/- Helper for Theorem 11.1: coordinatewise Euclidean subdifferential membership already implies
that the raw tuple lies in the effective domain of the block-separable penalty. This is the
feasibility half of the reverse direction, independent of the unresolved raw/`PiLp` stationarity
transport. -/
private lemma mem_effectiveDomain_separableSum_of_forall_memEuclideanSubdifferential
    (hcoord : ∀ i, -(block_gradient i x) ∈ innerProductSubdifferential (g i) (x i)) :
    x ∈ effective_domain (separableSum g) := by
  rw [mem_effective_domain, separableSum_apply]
  refine ereal_sum_lt_top Finset.univ (fun i ↦ g i (x i)) ?_
  intro i _
  have hi :
      x i ∈ effective_domain (g i) := by
    have hmem := hcoord i
    rw [mem_innerProductSubdifferential_iff, mem_strongDualSubdifferential, mem_subdifferential] at hmem
    exact hmem.1
  exact mem_effective_domain.mp hi

/- Helper for Theorem 11.1: replacing one coordinate by another finite block value preserves the
effective domain of the block-separable penalty. -/
private lemma ambientToDual_apply_single_eq_blockToDual_apply
    (j : ι) (v : (i : ι) → Ei i) (d : Ei j) :
    (InnerProductSpace.toDualMap ℝ ((i : ι) → Ei i) v) (Pi.single j d : (i : ι) → Ei i) =
      (InnerProductSpace.toDualMap ℝ (Ei j) (v j)) d := by
  rw [(target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_1.0.tupleToDualMap_apply_eq_sum"), InnerProductSpace.toDualMap_apply_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

/- Helper for Theorem 11.1: differentiating the raw one-block update in the coordinate variable
recovers the owner-stable singleton insertion map. -/
private lemma rawBlockCoordinateUpdate_hasFDerivAt
    (x : (i : ι) → Ei i) (j : ι) :
    HasFDerivAt
      (fun y : Ei j ↦ block_coordinate_update x j (y - x j))
      (.pi (Pi.single j (.id ℝ (Ei j))))
      (x j) := by
  have hrewrite :
      (fun y : Ei j ↦ block_coordinate_update x j (y - x j)) = Function.update x j := by
    funext y
    ext i
    by_cases hij : i = j
    · subst i
      simp [block_coordinate_update, Function.update]
    · simp [block_coordinate_update, Function.update, hij]
  -- The translated block update is exactly the standard `Function.update` map in the active block.
  rw [hrewrite]
  simpa using hasFDerivAt_update x (i := j) (y := x j)

/- Helper for Theorem 11.1: the owner-stable singleton insertion map applies to a block vector
exactly as the expected `Pi.single` insertion. -/
private lemma rawSingletonLinearMap_apply_eq_single
    (j : ι) (d : Ei j) :
    (ContinuousLinearMap.pi (Pi.single j (ContinuousLinearMap.id ℝ (Ei j)))) d =
      (Pi.single j d : (i : ι) → Ei i) := by
  -- Compare coordinates directly: the inserted block is `d` and every other block vanishes.
  ext i
  by_cases hij : i = j
  · subst i
    simp
  · simp [hij]

/- Helper for Theorem 11.1: the owner-stable singleton insertion map is exactly the canonical
`ContinuousLinearMap.single`. -/
private lemma rawSingletonLinearMap_eq_single
    (j : ι) :
    ContinuousLinearMap.pi (Pi.single j (ContinuousLinearMap.id ℝ (Ei j))) =
      ContinuousLinearMap.single ℝ Ei j := by
  -- Compare both linear maps coordinatewise on an arbitrary block vector.
  ext d i
  by_cases hij : i = j
  · subst i
    simp
  · simp [hij]

/- Helper for Theorem 11.1: differentiating the raw one-block update in the coordinate variable
recovers the canonical singleton insertion map. -/
private lemma rawBlockCoordinateUpdate_hasFDerivAt_single
    (x : (i : ι) → Ei i) (j : ι) :
    HasFDerivAt
      (fun y : Ei j ↦ block_coordinate_update x j (y - x j))
      (ContinuousLinearMap.single ℝ Ei j)
      (x j) := by
  -- Rewrite the owner-stable derivative into the canonical singleton insertion spelling once.
  simpa [rawSingletonLinearMap_eq_single (Ei := Ei) j] using
    rawBlockCoordinateUpdate_hasFDerivAt (Ei := Ei) x j

/- Helper for Theorem 11.1: translating the one-block slice from displacement `0` to the actual
coordinate `x_j` preserves the prescribed block derivative. -/
private lemma ambientToDual_comp_blockSingle_eq_blockToDual
    (j : ι) (v : (i : ι) → Ei i) :
    (InnerProductSpace.toDualMap ℝ ((i : ι) → Ei i) v).comp
        (ContinuousLinearMap.single ℝ Ei j) =
      InnerProductSpace.toDualMap ℝ (Ei j) (v j) := by
  ext d
  simpa [ContinuousLinearMap.comp_apply] using
    ambientToDual_apply_single_eq_blockToDual_apply (Ei := Ei) j v d

/- Helper for Theorem 11.1: on `interior (effective_domain f)`, the `j`-th ambient gradient
coordinate of `x ↦ (f x).toReal` agrees with the Chapter 11 block gradient. -/
private lemma negGradientDual_apply_single_eq_negativeBlockPairing
    (hf_toReal_differentiableOn_interior_effective_domain :
      DifferentiableOn ℝ (fun y ↦ (f y).toReal) (interior (effective_domain f)))
    (hblock_partial_gradient_spec :
      ∀ i {x : (j : ι) → Ei j},
        x ∈ interior (effective_domain f) →
          HasFDerivAt (block_coordinate_slice f x i)
            (InnerProductSpace.toDualMap ℝ (Ei i) (block_gradient i x)) 0)
    {xPoint : (i : ι) → Ei i}
    (hxPoint : xPoint ∈ interior (effective_domain f))
    (j : ι)
    (d : Ei j) :
    ((-InnerProductSpace.toDual ℝ ((i : ι) → Ei i)
        (∇ (fun y : (i : ι) → Ei i ↦ (f y).toReal) xPoint) :
        Module.Dual ℝ ((i : ι) → Ei i))) (Pi.single j d : (i : ι) → Ei i) =
      inner ℝ (-(block_gradient j xPoint)) d := by
  have hcoord :
      (∇ (fun y : (i : ι) → Ei i ↦ (f y).toReal) xPoint) j = block_gradient j xPoint :=
    (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_1.0.ambientGradientCoordinate_eq_blockGradient")
      hf_toReal_differentiableOn_interior_effective_domain
      hblock_partial_gradient_spec
      hxPoint
      j
  calc
    ((-InnerProductSpace.toDual ℝ ((i : ι) → Ei i)
        (∇ (fun y : (i : ι) → Ei i ↦ (f y).toReal) xPoint) :
        Module.Dual ℝ ((i : ι) → Ei i))) (Pi.single j d : (i : ι) → Ei i) =
        (InnerProductSpace.toDualMap ℝ ((i : ι) → Ei i)
          (-(∇ (fun y : (i : ι) → Ei i ↦ (f y).toReal) xPoint)) :
            Module.Dual ℝ ((i : ι) → Ei i)) (Pi.single j d : (i : ι) → Ei i) := by
          rw [(target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_1.0.negToDual_eq_toDualMap_neg")]
    _ = (InnerProductSpace.toDualMap ℝ (Ei j)
          ((-(∇ (fun y : (i : ι) → Ei i ↦ (f y).toReal) xPoint)) j)) d := by
          exact ambientToDual_apply_single_eq_blockToDual_apply (Ei := Ei) j _ d
    _ = inner ℝ (-(block_gradient j xPoint)) d := by
          simp [InnerProductSpace.toDualMap_apply_apply, hcoord]

/- Helper for Theorem 11.1: a real-valued support inequality for the aggregate separable sum
rewrites back to the corresponding Chapter 3 `EReal` subgradient inequality. -/
private lemma blockSubgradient_eval_le_toReal_sub
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    {x : (i : ι) → Ei i} {i : ι}
    (hmem : -(block_gradient i x) ∈ innerProductSubdifferential (g i) (x i))
    {yi : Ei i} (hyi : yi ∈ effective_domain (g i)) :
    inner ℝ (-(block_gradient i x)) (yi - x i) ≤
      (g i yi).toReal - (g i (x i)).toReal := by
  rw [mem_innerProductSubdifferential_iff, mem_strongDualSubdifferential, mem_subdifferential,
    is_subgradient_at_iff_forall_mem_effective_domain] at hmem
  rcases hmem with ⟨hxi, hineq⟩
  have hxi_ne_bot : g i (x i) ≠ ⊥ := (hg_proper i).ne_bot (x i)
  have hyi_ne_bot : g i yi ≠ ⊥ := (hg_proper i).ne_bot yi
  have hxi_ne_top : g i (x i) ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hxi)
  have hyi_ne_top : g i yi ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hyi)
  have hreal_add :
      (g i (x i)).toReal +
          InnerProductSpace.toDualMap ℝ (Ei i) (-(block_gradient i x)) (yi - x i) ≤
        (g i yi).toReal := by
    -- Rewrite the owner inequality into `ℝ` after identifying both function values as finite.
    have hineq' := hineq yi hyi
    rw [ge_iff_le, (EReal.coe_toReal hyi_ne_top hyi_ne_bot).symm,
      (EReal.coe_toReal hxi_ne_top hxi_ne_bot).symm] at hineq'
    have hineq'' :
        (((g i (x i)).toReal : ℝ) : EReal) +
            (((InnerProductSpace.toDualMap ℝ (Ei i) (-(block_gradient i x)) (yi - x i)) : ℝ) :
              EReal) ≤
          (((g i yi).toReal : ℝ) : EReal) := by
      simpa [EReal.coe_add] using hineq'
    exact_mod_cast hineq''
  have hpair :
      (g i (x i)).toReal + inner ℝ (-(block_gradient i x)) (yi - x i) ≤
        (g i yi).toReal := by
    simpa [InnerProductSpace.toDualMap_apply_apply] using hreal_add
  linarith

/- Helper for Theorem 11.1: a real-valued block support inequality rewrites back to the Chapter 3
`EReal` subgradient inequality on the active block. -/
private lemma BlockStationarity.coordinatewise_of_subgradient
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hf_toReal_differentiableOn_interior_effective_domain :
      DifferentiableOn ℝ (fun y ↦ (f y).toReal) (interior (effective_domain f)))
    (hblock_partial_gradient_spec :
      ∀ i {x : (j : ι) → Ei j},
        x ∈ interior (effective_domain f) →
          HasFDerivAt (block_coordinate_slice f x i)
            (InnerProductSpace.toDualMap ℝ (Ei i) (block_gradient i x)) 0)
    {x : (i : ι) → Ei i}
    (hx : x ∈ interior (effective_domain f)) :
    ((-InnerProductSpace.toDual ℝ ((i : ι) → Ei i)
        (∇ (fun y : (i : ι) → Ei i ↦ (f y).toReal) x) :
        Module.Dual ℝ ((i : ι) → Ei i))) ∈ subdifferential (separableSum g) x →
      ∀ i, -(block_gradient i x) ∈ innerProductSubdifferential (g i) (x i) := by
  intro hnegSub i
  have hnegSub' := hnegSub
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain] at hnegSub'
  rcases hnegSub' with ⟨hxSep, _⟩
  have hxi :
      x i ∈ effective_domain (g i) :=
    block_mem_effective_domain_of_mem_separableSum_effective_domain g hg_proper hxSep i
  rw [mem_innerProductSubdifferential_iff, mem_strongDualSubdifferential, mem_subdifferential,
    is_subgradient_at_iff_forall_mem_effective_domain]
  refine ⟨hxi, ?_⟩
  intro yi hyi
  have hblockReal :
      inner ℝ (-(block_gradient i x)) (yi - x i) ≤
        (g i yi).toReal - (g i (x i)).toReal :=
    (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_1.0.BlockStationarity.block_support_of_subgradient")
      hg_proper
      hf_toReal_differentiableOn_interior_effective_domain
      hblock_partial_gradient_spec
      hx
      hnegSub
      hyi
  -- Convert the real block support inequality back to the Chapter 3 owner form.
  exact
    (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_1.0.blockSupport_toERealInequality")
      hg_proper
      hxi
      hyi
      hblockReal

/- Helper for Theorem 11.1: the stationary negative-gradient functional evaluates on a tuple
displacement as the sum of the blockwise negative-gradient pairings. -/
private lemma negGradientDual_eval_le_separableSum_toRealDiff_of_forall_coordinatewise
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hf_toReal_differentiableOn_interior_effective_domain :
      DifferentiableOn ℝ (fun y ↦ (f y).toReal) (interior (effective_domain f)))
    (hblock_partial_gradient_spec :
      ∀ i {x : (j : ι) → Ei j},
        x ∈ interior (effective_domain f) →
          HasFDerivAt (block_coordinate_slice f x i)
            (InnerProductSpace.toDualMap ℝ (Ei i) (block_gradient i x)) 0)
    {x : (i : ι) → Ei i}
    (hx : x ∈ interior (effective_domain f))
    (hcoord : ∀ i, -(block_gradient i x) ∈ innerProductSubdifferential (g i) (x i))
    {y : (i : ι) → Ei i}
    (hy : y ∈ effective_domain (separableSum g)) :
    ((-InnerProductSpace.toDual ℝ ((i : ι) → Ei i)
        (∇ (fun z : (i : ι) → Ei i ↦ (f z).toReal) x) :
        Module.Dual ℝ ((i : ι) → Ei i))) (y - x) ≤
      (separableSum g y).toReal - (separableSum g x).toReal := by
  let negDeriv : Module.Dual ℝ ((i : ι) → Ei i) :=
    ((-InnerProductSpace.toDual ℝ ((i : ι) → Ei i)
        (∇ (fun z : (i : ι) → Ei i ↦ (f z).toReal) x) :
      Module.Dual ℝ ((i : ι) → Ei i)))
  have hxSep :
      x ∈ effective_domain (separableSum g) :=
    mem_effectiveDomain_separableSum_of_forall_memEuclideanSubdifferential
      (g := g)
      (block_gradient := block_gradient)
      (x := x)
      hcoord
  have hcoordReal :
      ∀ j, inner ℝ (-(block_gradient j x)) (y j - x j) ≤
        (g j (y j)).toReal - (g j (x j)).toReal := by
    intro j
    have hyj :
        y j ∈ effective_domain (g j) :=
      block_mem_effective_domain_of_mem_separableSum_effective_domain g hg_proper hy j
    exact
      blockSubgradient_eval_le_toReal_sub
        (g := g)
        (block_gradient := block_gradient)
        hg_proper
        (hcoord j)
        hyj
  calc
    negDeriv (y - x) = ∑ j, inner ℝ (-(block_gradient j x)) ((y - x) j) := by
          exact
            (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_1.0.BlockStationarity.neg_gradient_apply_sub")
              hf_toReal_differentiableOn_interior_effective_domain
              hblock_partial_gradient_spec
              hx
    _ ≤ ∑ j, ((g j (y j)).toReal - (g j (x j)).toReal) := by
          refine Finset.sum_le_sum ?_
          intro j _
          exact hcoordReal j
    _ = (separableSum g y).toReal - (separableSum g x).toReal := by
          symm
          exact (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_1.0.separableSum_toRealDiff_eq_sum_coordinateDiff") hg_proper hxSep hy

/- Helper for Theorem 11.1: coordinatewise Euclidean block-subgradient conditions imply the
aggregate stationary subdifferential condition. -/
private lemma negGradientDual_memSubdifferentialSeparableSum_of_forall_coordinatewise
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hf_toReal_differentiableOn_interior_effective_domain :
      DifferentiableOn ℝ (fun y ↦ (f y).toReal) (interior (effective_domain f)))
    (hblock_partial_gradient_spec :
      ∀ i {x : (j : ι) → Ei j},
        x ∈ interior (effective_domain f) →
          HasFDerivAt (block_coordinate_slice f x i)
            (InnerProductSpace.toDualMap ℝ (Ei i) (block_gradient i x)) 0)
    {x : (i : ι) → Ei i}
    (hx : x ∈ interior (effective_domain f))
    (hcoord : ∀ i, -(block_gradient i x) ∈ innerProductSubdifferential (g i) (x i)) :
    ((-InnerProductSpace.toDual ℝ ((i : ι) → Ei i)
        (∇ (fun y : (i : ι) → Ei i ↦ (f y).toReal) x) :
        Module.Dual ℝ ((i : ι) → Ei i))) ∈
      subdifferential (separableSum g) x := by
  let negDeriv : Module.Dual ℝ ((i : ι) → Ei i) :=
    ((-InnerProductSpace.toDual ℝ ((i : ι) → Ei i)
        (∇ (fun y : (i : ι) → Ei i ↦ (f y).toReal) x) :
      Module.Dual ℝ ((i : ι) → Ei i)))
  have hxSep :
      x ∈ effective_domain (separableSum g) :=
    mem_effectiveDomain_separableSum_of_forall_memEuclideanSubdifferential
      (g := g)
      (block_gradient := block_gradient)
      (x := x)
      hcoord
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
  refine ⟨hxSep, ?_⟩
  intro y hy
  have hreal :
      negDeriv (y - x) ≤ (separableSum g y).toReal - (separableSum g x).toReal :=
    negGradientDual_eval_le_separableSum_toRealDiff_of_forall_coordinatewise
      (f := f)
      (g := g)
      (block_gradient := block_gradient)
      hg_proper
      hf_toReal_differentiableOn_interior_effective_domain
      hblock_partial_gradient_spec
      hx
      hcoord
      hy
  -- Convert the real aggregate support inequality back to the Chapter 3 owner inequality.
  exact
    (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_1.0.separableSumSupport_toERealInequality")
      hg_proper
      hxSep
      hy
      hreal

/- Helper for Theorem 11.1: package the transported finite-dimensional tuple instance in the
form expected by the stationary-point owner. Assuming the source hypotheses that each block
penalty `g_i` is proper,
closed, and convex, that `f` is proper and closed with convex effective domain, that
`effective_domain (separableSum g)` lies in `interior (effective_domain f)`, and that the chosen
block map `block_gradient i x` is the gradient of the `i`-th block slice `d ↦ f(x + 𝒰[i] d)` on
that interior, a point `x` is stationary for `f + separableSum g` if and only if every block
satisfies the coordinatewise subdifferential condition `-(block_gradient i x) ∈
innerProductSubdifferential (g i) (x i)`. -/
private abbrev source0_rawTupleFiniteDimensionalMain :
    FiniteDimensional ℝ ((i : ι) → Ei i) :=
  source0_rawTupleFiniteDimensionalBase (ι := ι) (Ei := Ei)

/- Helper for Theorem 11.1: raw stationarity implies the coordinatewise Euclidean
subdifferential conditions. -/
private lemma coordinatewiseEuclideanSubdifferential_of_isStationaryPoint
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain (separableSum g) ⊆ interior (effective_domain f))
    (hf_toReal_differentiableOn_interior_effective_domain :
      DifferentiableOn ℝ (fun y ↦ (f y).toReal) (interior (effective_domain f)))
    (hblock_partial_gradient_spec :
      ∀ i {x : (j : ι) → Ei j},
        x ∈ interior (effective_domain f) →
          HasFDerivAt (block_coordinate_slice f x i)
            (InnerProductSpace.toDualMap ℝ (Ei i) (block_gradient i x)) 0)
    (x : (i : ι) → Ei i) :
    is_stationary_point f (separableSum g) x →
      ∀ i, -(block_gradient i x) ∈ innerProductSubdifferential (g i) (x i) := by
  intro hstationary
  rw [is_stationary_point_iff] at hstationary
  rcases hstationary with ⟨_, hnegSub⟩
  have hnegSub' := hnegSub
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain] at hnegSub'
  rcases hnegSub' with ⟨hxSep, _⟩
  have hx : x ∈ interior (effective_domain f) :=
    hg_effective_domain_subset_interior_f_effective_domain hxSep
  exact
    BlockStationarity.coordinatewise_of_subgradient
      (f := f)
      (g := g)
      (block_gradient := block_gradient)
      hg_proper
      hf_toReal_differentiableOn_interior_effective_domain
      hblock_partial_gradient_spec
      hx
      hnegSub

/- Helper for Theorem 11.1: the coordinatewise Euclidean subdifferential conditions imply raw
stationarity. -/
private lemma isStationaryPoint_of_coordinatewiseEuclideanSubdifferential
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain (separableSum g) ⊆ interior (effective_domain f))
    (hf_toReal_differentiableOn_interior_effective_domain :
      DifferentiableOn ℝ (fun y ↦ (f y).toReal) (interior (effective_domain f)))
    (hblock_partial_gradient_spec :
      ∀ i {x : (j : ι) → Ei j},
        x ∈ interior (effective_domain f) →
          HasFDerivAt (block_coordinate_slice f x i)
            (InnerProductSpace.toDualMap ℝ (Ei i) (block_gradient i x)) 0)
    (x : (i : ι) → Ei i) :
    (∀ i, -(block_gradient i x) ∈ innerProductSubdifferential (g i) (x i)) →
      is_stationary_point f (separableSum g) x := by
  intro hcoord
  have hxSep :
      x ∈ effective_domain (separableSum g) :=
    mem_effectiveDomain_separableSum_of_forall_memEuclideanSubdifferential
      (g := g)
      (block_gradient := block_gradient)
      (x := x)
      hcoord
  have hx : x ∈ interior (effective_domain f) :=
    hg_effective_domain_subset_interior_f_effective_domain hxSep
  have hdiff :
      is_differentiable_at f x := by
    refine ⟨?_, ?_⟩
    · simpa [finite_domain_eq_effective_domain (f := f) (fun y ↦ hf_proper.ne_bot y)] using hx
    · exact
        (hf_toReal_differentiableOn_interior_effective_domain x hx).differentiableAt
          (isOpen_interior.mem_nhds hx)
  have hnegSub :
      (-InnerProductSpace.toDual ℝ ((i : ι) → Ei i)
          (∇ (fun y : (i : ι) → Ei i ↦ (f y).toReal) x) :
          Module.Dual ℝ ((i : ι) → Ei i)) ∈
        subdifferential (separableSum g) x :=
    negGradientDual_memSubdifferentialSeparableSum_of_forall_coordinatewise
      (f := f)
      (g := g)
      (block_gradient := block_gradient)
      hg_proper
      hf_toReal_differentiableOn_interior_effective_domain
      hblock_partial_gradient_spec
      hx
      hcoord
  rw [is_stationary_point_iff]
  exact ⟨hdiff, hnegSub⟩

/- Theorem 11.1 (1): assuming the source hypotheses that each block penalty `g_i` is proper,
closed, and convex, that `f` is proper and closed with convex effective domain, that
`effective_domain (separableSum g)` lies in `interior (effective_domain f)`, and that the chosen
block map `block_gradient i x` is the gradient of the `i`-th block slice `d ↦ f(x + 𝒰[i] d)` on
that interior, a point `x` is stationary for `f + separableSum g` if and only if every block
satisfies the coordinatewise subdifferential condition `-(block_gradient i x) ∈
innerProductSubdifferential (g i) (x i)`. -/
theorem BlockStationarity.source0_iff_coordinatewise
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (hf_closed : LowerSemicontinuous f)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain (separableSum g) ⊆ interior (effective_domain f))
    (hf_toReal_differentiableOn_interior_effective_domain :
      DifferentiableOn ℝ (fun y ↦ (f y).toReal) (interior (effective_domain f)))
    (hblock_partial_gradient_spec :
      ∀ i {x : (j : ι) → Ei j},
        x ∈ interior (effective_domain f) →
          HasFDerivAt (block_coordinate_slice f x i)
            (InnerProductSpace.toDualMap ℝ (Ei i) (block_gradient i x)) 0)
    (x : (i : ι) → Ei i) :
    @is_stationary_point ((i : ι) → Ei i)
      (rawTupleNormedAddCommGroup (ι := ι) (Ei := Ei))
      (rawTupleInnerProductSpace (ι := ι) (Ei := Ei))
      (source0_rawTupleFiniteDimensionalMain (ι := ι) (Ei := Ei))
      f
      (separableSum g)
      x ↔
      ∀ i, -(block_gradient i x) ∈ innerProductSubdifferential (g i) (x i) := by
  constructor
  · exact
      coordinatewiseEuclideanSubdifferential_of_isStationaryPoint
        (f := f)
        (g := g)
        (block_gradient := block_gradient)
        hg_proper
        hg_effective_domain_subset_interior_f_effective_domain
        hf_toReal_differentiableOn_interior_effective_domain
        hblock_partial_gradient_spec
        x
  · exact
      isStationaryPoint_of_coordinatewiseEuclideanSubdifferential
        (f := f)
        (g := g)
        (block_gradient := block_gradient)
        hf_proper
        hg_proper
        hg_effective_domain_subset_interior_f_effective_domain
        hf_toReal_differentiableOn_interior_effective_domain
        hblock_partial_gradient_spec
        x

/- Stationarity of a smooth term plus a separable penalty is equivalent to membership of
each negative block gradient in the corresponding Euclidean subdifferential. -/
@[deprecated BlockStationarity.source0_iff_coordinatewise (since := "2026-10-20")]
alias source0_is_stationary_point_iff_coordinatewise_negative_block_gradient_mem_euclideanSubdifferential :=
  BlockStationarity.source0_iff_coordinatewise

/- Helper for Theorem 11.1: under the same source hypotheses as part (1), stationarity forces
every positive-stepsize block residual to vanish. For any positive block
stepsizes `M_i > 0` and any point `x`, stationarity of `f + separableSum g` is equivalent to the
vanishing of the raw Chapter 11 block residuals `source0_G[M i; g, block_gradient, hg_proper, hg_closed,
hg_convex] x i` for every block `i`. -/
private lemma source0_blockPartialGradientMapping_eq_zero_of_isStationaryPoint
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (hf_closed : LowerSemicontinuous f)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain (separableSum g) ⊆ interior (effective_domain f))
    (hf_toReal_differentiableOn_interior_effective_domain :
      DifferentiableOn ℝ (fun y ↦ (f y).toReal) (interior (effective_domain f)))
    (hblock_partial_gradient_spec :
      ∀ i {x : (j : ι) → Ei j},
        x ∈ interior (effective_domain f) →
          HasFDerivAt (block_coordinate_slice f x i)
            (InnerProductSpace.toDualMap ℝ (Ei i) (block_gradient i x)) 0)
    (M : (i : ι) → PosReal) (x : (i : ι) → Ei i) :
    is_stationary_point f (separableSum g) x →
      ∀ i, source0_G[M i; g, block_gradient, hg_proper, hg_closed, hg_convex] x i = 0 := by
  intro hstationary i
  have hcoord :
      ∀ j, -(block_gradient j x) ∈ innerProductSubdifferential (g j) (x j) :=
    (BlockStationarity.source0_iff_coordinatewise
      (f := f)
      (g := g)
      (block_gradient := block_gradient)
      hf_proper
      hg_proper
      hg_closed
      hg_convex
      hf_closed
      hf_effective_domain_convex
      hg_effective_domain_subset_interior_f_effective_domain
      hf_toReal_differentiableOn_interior_effective_domain
      hblock_partial_gradient_spec
      x).1 hstationary
  exact
    (BlockStationarity.raw_residual_eq_zero_iff
      (g := g)
      (block_gradient := block_gradient)
      hg_proper
      hg_closed
      hg_convex
      (M i)
      x
      i).2
      (hcoord i)

/- Helper for Theorem 11.1: vanishing of all block residuals implies stationarity. -/
private lemma source0_isStationaryPoint_of_blockPartialGradientMapping_eq_zero
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (hf_closed : LowerSemicontinuous f)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain (separableSum g) ⊆ interior (effective_domain f))
    (hf_toReal_differentiableOn_interior_effective_domain :
      DifferentiableOn ℝ (fun y ↦ (f y).toReal) (interior (effective_domain f)))
    (hblock_partial_gradient_spec :
      ∀ i {x : (j : ι) → Ei j},
        x ∈ interior (effective_domain f) →
          HasFDerivAt (block_coordinate_slice f x i)
            (InnerProductSpace.toDualMap ℝ (Ei i) (block_gradient i x)) 0)
    (M : (i : ι) → PosReal) (x : (i : ι) → Ei i) :
    (∀ i, source0_G[M i; g, block_gradient, hg_proper, hg_closed, hg_convex] x i = 0) →
      is_stationary_point f (separableSum g) x := by
  intro hzero
  refine
    (BlockStationarity.source0_iff_coordinatewise
      (f := f)
      (g := g)
      (block_gradient := block_gradient)
      hf_proper
      hg_proper
      hg_closed
      hg_convex
      hf_closed
      hf_effective_domain_convex
      hg_effective_domain_subset_interior_f_effective_domain
      hf_toReal_differentiableOn_interior_effective_domain
      hblock_partial_gradient_spec
      x).2 ?_
  intro i
  exact
    (BlockStationarity.raw_residual_eq_zero_iff
      (g := g)
      (block_gradient := block_gradient)
      hg_proper
      hg_closed
      hg_convex
      (M i)
      x
      i).1
      (hzero i)

/- Part (2) of Theorem 11.1: under the same source hypotheses as part (1), for any positive block
stepsizes `M_i > 0` and any point `x`, stationarity of `f + separableSum g` is equivalent to the
vanishing of the raw Chapter 11 block residuals `source0_G[M i; g, block_gradient, hg_proper, hg_closed,
hg_convex] x i` for every block `i`. -/
theorem source0_is_stationary_point_iff_block_partial_gradient_mapping_eq_zero
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (hf_closed : LowerSemicontinuous f)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain (separableSum g) ⊆ interior (effective_domain f))
    (hf_toReal_differentiableOn_interior_effective_domain :
      DifferentiableOn ℝ (fun y ↦ (f y).toReal) (interior (effective_domain f)))
    (hblock_partial_gradient_spec :
      ∀ i {x : (j : ι) → Ei j},
        x ∈ interior (effective_domain f) →
          HasFDerivAt (block_coordinate_slice f x i)
            (InnerProductSpace.toDualMap ℝ (Ei i) (block_gradient i x)) 0)
    (M : (i : ι) → PosReal) (x : (i : ι) → Ei i) :
    @is_stationary_point ((i : ι) → Ei i)
      (rawTupleNormedAddCommGroup (ι := ι) (Ei := Ei))
      (rawTupleInnerProductSpace (ι := ι) (Ei := Ei))
      (source0_rawTupleFiniteDimensionalMain (ι := ι) (Ei := Ei))
      f
      (separableSum g)
      x ↔
      ∀ i, source0_G[M i; g, block_gradient, hg_proper, hg_closed, hg_convex] x i = 0 := by
  constructor
  · exact
      source0_blockPartialGradientMapping_eq_zero_of_isStationaryPoint
        (f := f)
        (g := g)
        (block_gradient := block_gradient)
        hf_proper
        hg_proper
        hg_closed
        hg_convex
        hf_closed
        hf_effective_domain_convex
        hg_effective_domain_subset_interior_f_effective_domain
        hf_toReal_differentiableOn_interior_effective_domain
        hblock_partial_gradient_spec
        M
        x
  · exact
      source0_isStationaryPoint_of_blockPartialGradientMapping_eq_zero
        (f := f)
        (g := g)
        (block_gradient := block_gradient)
        hf_proper
        hg_proper
        hg_closed
        hg_convex
        hf_closed
        hf_effective_domain_convex
        hg_effective_domain_subset_interior_f_effective_domain
        hf_toReal_differentiableOn_interior_effective_domain
        hblock_partial_gradient_spec
        M
        x

end Main

end
