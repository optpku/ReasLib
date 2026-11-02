import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_17
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_35
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_6
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_2
import FirstOrderMethodsOptimization_Beck_2017.Chap14.AlternatingMinimizationCompositeModel
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Definition_14_2
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Lemma_14_2
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Proposition_14_2
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap11.Theorem_11_1
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap11.Theorem_11_2
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe u v

open scoped BigOperators Gradient

section

/- `Lemma 14.2` is a `bridge/view` item. The source-facing coordinatewise minimum owner is
`is_coordinatewise_minimum`, the canonical Chapter 14 regularity owner is
`IsAlternatingMinimizationCompositeModel`, and the downstream Chapter 3 owner is
`is_stationary_point`. The theorem should therefore expose the model assumptions through the
existing owner class instead of restating its fields as a second public hypothesis bundle.

This file must use the canonical raw-tuple Euclidean owner imported from Chapter 11, not an
arbitrary ambient inner product on `((i : Fin p) → Ei i)`, because the source proof identifies the
one-block gradient `∇ \\tilde f_i (x_i^*)` with the canonical block gradient `∇_i f (x^*)`. -/

variable {p : ℕ} {Ei : Fin p → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [hrawTupleFiniteDimensional : FiniteDimensional ℝ ((i : Fin p) → Ei i)]

variable {f : ((i : Fin p) → Ei i) → EReal} {g : (i : Fin p) → Ei i → EReal}

local notation "F" => composite_model_objective f (separableSum g)
local notation "toPiLp" =>
  ContinuousLinearEquiv.symm (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei)

attribute [-instance] Pi.seminormedAddCommGroup Pi.normedAddCommGroup Pi.normedSpace

local instance source0_lemma14_2_rawTupleNormedAddCommGroup :
    NormedAddCommGroup ((i : Fin p) → Ei i) :=
  rawTupleNormedAddCommGroup (ι := Fin p) (Ei := Ei)

local instance source0_lemma14_2_rawTupleNormedSpace : NormedSpace ℝ ((i : Fin p) → Ei i) :=
  rawTupleNormedSpace (ι := Fin p) (Ei := Ei)

local instance source0_lemma14_2_rawTupleInnerProductSpace :
    InnerProductSpace ℝ ((i : Fin p) → Ei i) :=
  rawTupleInnerProductSpace (ι := Fin p) (Ei := Ei)

local instance source0_lemma14_2_rawTupleFiniteDimensional :
    FiniteDimensional ℝ ((i : Fin p) → Ei i) :=
  rawTupleFiniteDimensional (ι := Fin p) (Ei := Ei)

local instance source0_lemma14_2_blockFiniteDimensional (i : Fin p) : FiniteDimensional ℝ (Ei i) :=
  blockFiniteDimensional (ι := Fin p) (Ei := Ei) i

local instance source0_lemma14_2_blockCompleteSpace (i : Fin p) : CompleteSpace (Ei i) :=
  blockCompleteSpace (ι := Fin p) (Ei := Ei) i

/- Helper for Lemma 14.2: the singleton block insertion is additive in the ambient product
owner. -/
theorem source0_coordinatewise_negative_gradient_mem_euclideanSubdifferential_of_coordinatewise_minimum
    (hmodel : IsAlternatingMinimizationCompositeModel f g)
    {xStar : (i : Fin p) → Ei i}
    (hcoord : is_coordinatewise_minimum F xStar) :
    ∀ i : Fin p,
      -((∇ (fun y : (i : Fin p) → Ei i ↦ (f y).toReal) xStar) i) ∈
        innerProductSubdifferential (g i) (xStar i) := by
  intro i
  have hxSep :
      xStar ∈ effective_domain (separableSum g) :=
    (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Lemma_14_2.0.memEffectiveDomainSeparableSum_of_coordinatewiseMinimum") hmodel hcoord
  have hxInterior :
      xStar ∈ interior (effective_domain f) :=
    hmodel.g_effective_domain_subset_interior_f_effective_domain hxSep
  have hxBlock :
      xStar i ∈ effective_domain (g i) := by
    simpa using
      block_mem_effective_domain_of_mem_separableSum_effective_domain
        g
        hmodel.g_proper
        hxSep
        i
  have hinactive_ne_bot :
      (∑ j ∈ Finset.univ.erase i, g j (if j.1 < i.1 then xStar j else xStar j)) ≠ ⊥ := by
    simpa using
      ereal_sum_ne_bot
        (Finset.univ.erase i)
        (fun j ↦ g j (xStar j))
        (fun j _ ↦ (hmodel.g_proper j).ne_bot (xStar j))
  have hactive_ne_bot :
      alternating_minimization_composite_block_objective f g xStar xStar i (xStar i) ≠ ⊥ := by
    -- At the current block value, both the smooth term and the active penalty are finite below.
    simpa [alternating_minimization_composite_block_objective,
      alternating_minimization_block_objective_base_apply] using
      ((EReal.add_ne_bot_iff : f xStar + g i (xStar i) ≠ ⊥ ↔
          f xStar ≠ ⊥ ∧ g i (xStar i) ≠ ⊥).2
        ⟨hmodel.f_ne_bot xStar, (hmodel.g_proper i).ne_bot (xStar i)⟩)
  have hinactive :
      (∑ j ∈ Finset.univ.erase i, g j (if j.1 < i.1 then xStar j else xStar j)) =
        (((∑ j ∈ Finset.univ.erase i, g j (if j.1 < i.1 then xStar j else xStar j)).toReal : ℝ) :
          EReal) := by
    -- Proposition 14.2 needs the frozen inactive penalty term to be a genuine finite constant.
    refine
      inactive_penalty_eq_coe_toReal_of_ne_bot_of_mem_effective_domain
        (f := f)
        (g := g)
        (xk := xStar)
        (xNext := xStar)
        (i := i)
        hinactive_ne_bot
        hactive_ne_bot
        ?_
    simpa using hcoord.mem_effective_domain
  have hminBlock :
      IsMinOn
        (alternating_minimization_composite_block_objective f g xStar xStar i)
        Set.univ
        (xStar i) := by
    -- Proposition 14.2 rewrites the full block minimum into the displayed one-block objective.
    exact
      (isMinOn_alternating_minimization_full_objective_iff_isMinOn_composite_block_objective
        (f := f)
        (g := g)
        (xk := xStar)
        (xNext := xStar)
        (i := i)
        hinactive
        (xStar i)).1
        (hcoord.isMinOn i)
  have hfBlockProper :
      IsProperExtendedRealFunction (alternating_minimization_block_objective f xStar xStar i) := by
    refine
      { ne_bot := ?_, effective_domain_nonempty := ?_ }
    · intro y
      simpa [alternating_minimization_block_objective_base_apply] using
        hmodel.f_ne_bot (Function.update xStar i y)
    · refine ⟨xStar i, ?_⟩
      simpa [alternating_minimization_block_objective_base_apply] using interior_subset hxInterior
  have hdomBlock :
      effective_domain (g i) ⊆
        interior (finite_domain (alternating_minimization_block_objective f xStar xStar i)) := by
    have hblockEq :
        alternating_minimization_block_objective f xStar xStar i =
          fun y : Ei i ↦ f (Function.update xStar i y) := by
      funext y
      simp [alternating_minimization_block_objective_base_apply]
    intro yi hyi
    -- Pull back the ambient interior-domain condition through the coordinate-update map.
    rw [hblockEq]
    exact
      (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Lemma_14_2.0.memInteriorFiniteDomain_updateSlice_of_mem_effectiveDomain")
        hmodel
        hxSep
        i
        hyi
  have hdiffBlock :
      is_differentiable_at (alternating_minimization_block_objective f xStar xStar i) (xStar i) := by
    refine ⟨hdomBlock hxBlock, ?_⟩
    -- The ambient derivative restriction gives differentiability of the one-block smooth slice.
    simpa [alternating_minimization_block_objective_base_apply] using
      ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Lemma_14_2.0.coordinateUpdate_toReal_hasFDerivAt") hmodel xStar hxInterior i).differentiableAt
  have hlocal :
      IsLocalMin
        (alternating_minimization_composite_block_objective f g xStar xStar i)
        (xStar i) :=
    hminBlock.isLocalMin (by simp)
  have hstationary :
      is_stationary_point
        (alternating_minimization_block_objective f xStar xStar i)
        (g i)
        (xStar i) :=
    is_stationary_point_of_isLocalMin
      hfBlockProper
      (hmodel.g_proper i)
      (hmodel.g_convex i)
      hdomBlock
      hxBlock
      hdiffBlock
      hlocal
  rw [is_stationary_point_iff] at hstationary
  have hupdateGradient :
      ∇ (fun y : Ei i ↦ (f (Function.update xStar i y)).toReal) (xStar i) =
        ((∇ (fun y : (j : Fin p) → Ei j ↦ (f y).toReal) xStar) i) := by
    have hgradHasFDerivAt :
        HasFDerivAt
          (fun y : Ei i ↦ (f (Function.update xStar i y)).toReal)
          (InnerProductSpace.toDualMap ℝ (Ei i)
            (∇ (fun y : Ei i ↦ (f (Function.update xStar i y)).toReal) (xStar i)))
          (xStar i) := by
      -- The update slice has a unique gradient at `xStar i`.
      convert!
        ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Lemma_14_2.0.coordinateUpdate_toReal_hasFDerivAt") hmodel xStar hxInterior i).differentiableAt.hasGradientAt.hasFDerivAt using 1 <;>
        ext d <;>
        simp [← InnerProductSpace.toDual_apply_eq_toDualMap_apply]
    have hdual :
        InnerProductSpace.toDualMap ℝ (Ei i)
          (∇ (fun y : Ei i ↦ (f (Function.update xStar i y)).toReal) (xStar i)) =
        InnerProductSpace.toDualMap ℝ (Ei i)
          ((∇ (fun y : (j : Fin p) → Ei j ↦ (f y).toReal) xStar) i) := by
      exact hgradHasFDerivAt.unique
        ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Lemma_14_2.0.coordinateUpdate_toReal_hasFDerivAt") hmodel xStar hxInterior i)
    exact (InnerProductSpace.toDualMap ℝ (Ei i)).injective hdual
  have hnegDual :
      (-InnerProductSpace.toDual ℝ (Ei i)
          (∇ (fun y : Ei i ↦ (f (Function.update xStar i y)).toReal) (xStar i)) :
          Module.Dual ℝ (Ei i)) =
        InnerProductSpace.toDualMap ℝ (Ei i)
          (-((∇ (fun y : (j : Fin p) → Ei j ↦ (f y).toReal) xStar) i)) := by
    -- Rewrite the stationary dual vector into the Euclidean subgradient spelling on `Ei i`.
    ext d
    simp [InnerProductSpace.toDual_apply_eq_toDualMap_apply, hupdateGradient]
  simp at hnegDual
  rw [mem_innerProductSubdifferential_iff]
  simpa [hnegDual] using! hstationary.2

/- Lemma 14.2: under the standing composite-model assumptions from Assumption 14.6, every
coordinate-wise minimum of the composite objective `F(x) = f(x) + ∑ i, g_i(x_i)` is a stationary
point of the composite problem `(14.9)`. The coordinate-wise minimum hypothesis uses the
source-facing owner predicate from Definition 14.2 directly on the block product, while the
regularity assumptions are supplied canonically by
`IsAlternatingMinimizationCompositeModel f g`. The proof route factors through the companion
blockwise subdifferential theorem
`coordinatewise_negative_gradient_mem_euclideanSubdifferential_of_coordinatewise_minimum`. -/
end
