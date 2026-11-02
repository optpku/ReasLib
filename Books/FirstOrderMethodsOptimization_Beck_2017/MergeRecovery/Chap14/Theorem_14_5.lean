import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_35
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_2
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Algorithm_14_3
import FirstOrderMethodsOptimization_Beck_2017.Chap14.CompositeObjectiveDomain
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Theorem_14_3_Helpers.PrefixState
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Theorem_14_3_Helpers.Recovery
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Theorem_14_5
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap03.Proposition_3_14
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap14.Lemma_14_2
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe u

open Filter
open scoped Topology Gradient

section

variable {p : ℕ} {Ei : Fin p → Type u}
variable [∀ i, NormedAddCommGroup (Ei i)]
variable [∀ i, InnerProductSpace ℝ (Ei i)]
variable [FiniteDimensional ℝ ((i : Fin p) → Ei i)]

attribute [-instance] Pi.seminormedAddCommGroup Pi.normedAddCommGroup Pi.normedSpace

local instance source0_theorem14_5_rawTupleNormedAddCommGroup :
    NormedAddCommGroup ((i : Fin p) → Ei i) :=
  rawTupleNormedAddCommGroup (ι := Fin p) (Ei := Ei)

local instance source0_theorem14_5_rawTupleNormedSpace : NormedSpace ℝ ((i : Fin p) → Ei i) :=
  rawTupleNormedSpace (ι := Fin p) (Ei := Ei)

local instance source0_theorem14_5_rawTupleInnerProductSpace :
    InnerProductSpace ℝ ((i : Fin p) → Ei i) :=
  rawTupleInnerProductSpace (ι := Fin p) (Ei := Ei)

local instance source0_theorem14_5_rawTupleFiniteDimensional :
    FiniteDimensional ℝ ((i : Fin p) → Ei i) :=
  rawTupleFiniteDimensional (ι := Fin p) (Ei := Ei)

local instance source0_theorem14_5_blockFiniteDimensional (i : Fin p) : FiniteDimensional ℝ (Ei i) :=
  blockFiniteDimensional (ι := Fin p) (Ei := Ei) i

local instance source0_theorem14_5_blockCompleteSpace (i : Fin p) : CompleteSpace (Ei i) :=
  blockCompleteSpace (ι := Fin p) (Ei := Ei) i

variable (f : ((i : Fin p) → Ei i) → ℝ)
variable (g : (i : Fin p) → Ei i → EReal)

local notation "F" => composite_model_objective f.toEReal (separableSum g)

-- Semantic recall note: the Chapter 14.5 optimality bridge is routed through
-- `Chap14/Lemma_14_2.lean`, `Chap14/Theorem_14_4.lean`, and `Chap03/Theorem_3_35.lean`, so the
-- smoothness needed downstream is already supplied by `IsAlternatingMinimizationCompositeModel
-- f.toEReal g`; it should not survive as a second public `ContDiffOn` hypothesis here.

/- This item is `source-facing` for the Chapter 14.5 convergence conclusion. The bounded-trajectory
half is already owned canonically by `alternating_minimization_trajectory_range_bounded` from
Theorem 14.3, so the new reusable surface here is the bridge from a cluster point of the
alternating-minimization trajectory to a global minimizer of the convex composite objective. The
textbook bundled statement is then kept as a thin source-facing wrapper around that canonical
boundedness owner and the cluster-point optimality bridge below. -/

variable (x : ℕ → (i : Fin p) → Ei i)

/- Under the Chapter 14.5 hypotheses, every coordinate-wise minimum of `F` is already a global
minimizer on the whole product space. This is the reusable bridge from the source-facing owner
`is_coordinatewise_minimum` to mathlib's `IsMinOn F Set.univ`, separated from the trajectory-
specific cluster-point wrapper below. The standing owner
`IsAlternatingMinimizationCompositeModel f.toEReal g` already carries the regularity needed by the
Chapter 14 to Chapter 3 bridge, so the only additional public optimality input here is convexity
of `f`. -/
private lemma alternatingMinimizationBlockSubgradientEvalLeToRealSub
    (hmodel : IsAlternatingMinimizationCompositeModel f.toEReal g)
    {z : (i : Fin p) → Ei i} {i : Fin p}
    (hsub : -((∇ f z) i) ∈ innerProductSubdifferential (g i) (z i))
    {yi : Ei i} (hyi : yi ∈ effective_domain (g i)) :
    inner ℝ (-((∇ f z) i)) (yi - z i) ≤
      (g i yi).toReal - (g i (z i)).toReal := by
  rw [mem_innerProductSubdifferential_iff, mem_strongDualSubdifferential, mem_subdifferential,
    is_subgradient_at_iff_forall_mem_effective_domain] at hsub
  rcases hsub with ⟨hzi, hineq⟩
  have hzi_ne_bot : g i (z i) ≠ ⊥ := (hmodel.g_proper i).ne_bot (z i)
  have hyi_ne_bot : g i yi ≠ ⊥ := (hmodel.g_proper i).ne_bot yi
  have hzi_ne_top : g i (z i) ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hzi)
  have hyi_ne_top : g i yi ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hyi)
  have hreal_add :
      (g i (z i)).toReal +
          InnerProductSpace.toDualMap ℝ (Ei i) (-((∇ f z) i)) (yi - z i) ≤
        (g i yi).toReal := by
    have hineq' := hineq yi hyi
    rw [ge_iff_le, (EReal.coe_toReal hyi_ne_top hyi_ne_bot).symm,
      (EReal.coe_toReal hzi_ne_top hzi_ne_bot).symm] at hineq'
    have hineq'' :
        (((g i (z i)).toReal : ℝ) : EReal) +
            (((InnerProductSpace.toDualMap ℝ (Ei i) (-((∇ f z) i)) (yi - z i) : ℝ)) : EReal) ≤
          (((g i yi).toReal : ℝ) : EReal) := by
      simpa [EReal.coe_add] using hineq'
    exact_mod_cast hineq''
  have hpair :
      (g i (z i)).toReal + inner ℝ (-((∇ f z) i)) (yi - z i) ≤
        (g i yi).toReal := by
    simpa [InnerProductSpace.toDualMap_apply_apply] using hreal_add
  linarith

/- Helper for Theorem 14.5: one stage of the refined prefix-state chain packages the next stage
limit as an explicit block update of the current stage limit, together with the exact block
argmin relation and the preserved objective value. -/
private lemma negativeGradientMemEuclideanSubdifferential_ofExactBlockArgmin
    (hmodel : IsAlternatingMinimizationCompositeModel f.toEReal g)
    {z : (i : Fin p) → Ei i} (i : Fin p)
    (hz : z ∈ effective_domain F)
    (hargmin : z i ∈ alternating_minimization_argmin F z i) :
    -((∇ f z) i) ∈ innerProductSubdifferential (g i) (z i) := by
  have hzSep :
      z ∈ effective_domain (separableSum g) :=
    (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Theorem_14_5.0.compositeObjectiveEffectiveDomainSubsetSeparable") (f := f) (g := g) hmodel hz
  have hzInterior :
      z ∈ interior (effective_domain f.toEReal) :=
    hmodel.g_effective_domain_subset_interior_f_effective_domain hzSep
  have hinactive_ne_bot :
      (∑ j ∈ Finset.univ.erase i, g j (if j.1 < i.1 then z j else z j)) ≠ ⊥ := by
    -- Every inactive block penalty avoids `⊥`, so the frozen inactive sum does too.
    simpa using
      ereal_sum_ne_bot
        (Finset.univ.erase i)
        (fun j ↦ g j (if j.1 < i.1 then z j else z j))
        (fun j _ ↦ (hmodel.g_proper j).ne_bot _)
  have hactive_ne_bot :
      alternating_minimization_composite_block_objective f.toEReal g z z i (z i) ≠ ⊥ := by
    -- At the current block value both the smooth slice and the active penalty are finite below.
    simpa [alternating_minimization_composite_block_objective_apply,
      alternating_minimization_block_objective_base_apply] using
      (EReal.add_ne_bot_iff.2
        ⟨hmodel.f_ne_bot z, (hmodel.g_proper i).ne_bot (z i)⟩)
  have hinactive :
      (∑ j ∈ Finset.univ.erase i, g j (if j.1 < i.1 then z j else z j)) =
        (((∑ j ∈ Finset.univ.erase i, g j (if j.1 < i.1 then z j else z j)).toReal : ℝ) :
          EReal) := by
    -- Proposition 14.2 needs the frozen inactive penalty to be a genuine finite constant.
    refine
      inactive_penalty_eq_coe_toReal_of_ne_bot_of_mem_effective_domain
        (f := f.toEReal)
        (g := g)
        (xk := z)
        (xNext := z)
        (i := i)
        hinactive_ne_bot
        hactive_ne_bot
        ?_
    simpa using hz
  have hminFull :
      IsMinOn
        (alternating_minimization_block_objective F z z i)
        Set.univ
        (z i) := by
    -- Rewrite the fixed-base argmin certificate into the full one-block objective spelling.
    exact (mem_alternating_minimization_argmin_iff).1 hargmin
  have hminBlock :
      IsMinOn
        (alternating_minimization_composite_block_objective f.toEReal g z z i)
        Set.univ
        (z i) := by
    -- Proposition 14.2 removes the inactive constant from the one-block objective.
    exact
      (isMinOn_alternating_minimization_full_objective_iff_isMinOn_composite_block_objective
        (f := f.toEReal)
        (g := g)
        (xk := z)
        (xNext := z)
        (i := i)
        hinactive
        (z i)).1
        hminFull
  have hxBlock :
      z i ∈ effective_domain (g i) :=
    (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Theorem_14_5.0.alternatingMinimizationBlockMemEffectiveDomain")
      (f := f)
      (g := g)
      hmodel
      hz
      i
  have hfBlockProper :
      IsProperExtendedRealFunction
        (alternating_minimization_block_objective f.toEReal z z i) := by
    refine
      { ne_bot := ?_
        effective_domain_nonempty := ?_ }
    · intro yi
      simpa [alternating_minimization_block_objective_base_apply] using
        hmodel.f_ne_bot (Function.update z i yi)
    · refine ⟨z i, ?_⟩
      simpa [alternating_minimization_block_objective_base_apply, effective_domain, Function.toEReal]
  have hdomBlock :
      effective_domain (g i) ⊆
        interior (finite_domain (alternating_minimization_block_objective f.toEReal z z i)) := by
    -- The real-valued smooth slice has full finite domain after coercion to `EReal`.
    intro yi hyi
    simp [alternating_minimization_block_objective_base_apply, finite_domain, effective_domain,
      Function.toEReal]
  have hdiffBlock :
      is_differentiable_at
        (alternating_minimization_block_objective f.toEReal z z i)
        (z i) := by
    refine ⟨hdomBlock hxBlock, ?_⟩
    -- Restrict the ambient derivative of `f` to the active coordinate slice.
    simpa [alternating_minimization_block_objective_base_apply] using
      ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Theorem_14_5.0.alternatingMinimizationCoordinateUpdateHasFDerivAt")
        (f := f)
        (g := g)
        hmodel
        hzInterior
        i).differentiableAt
  have hlocal :
      IsLocalMin
        (alternating_minimization_composite_block_objective f.toEReal g z z i)
        (z i) :=
    hminBlock.isLocalMin (by simp)
  have hstationary :
      is_stationary_point
        (alternating_minimization_block_objective f.toEReal z z i)
        (g i)
        (z i) :=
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
      ∇ (fun yi : Ei i ↦ f (Function.update z i yi)) (z i) =
        ((∇ f z) i) := by
    have hgradHasFDerivAt :
        HasFDerivAt
          (fun yi : Ei i ↦ f (Function.update z i yi))
          (InnerProductSpace.toDualMap ℝ (Ei i)
            (∇ (fun yi : Ei i ↦ f (Function.update z i yi)) (z i)))
          (z i) := by
      -- The one-block slice has a unique ambient gradient at the base point.
      simpa only using!
        ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Theorem_14_5.0.alternatingMinimizationCoordinateUpdateHasFDerivAt")
          (f := f)
          (g := g)
          hmodel
          hzInterior
          i).differentiableAt.hasGradientAt.hasFDerivAt
    have hdual :
        InnerProductSpace.toDualMap ℝ (Ei i)
          (∇ (fun yi : Ei i ↦ f (Function.update z i yi)) (z i)) =
        InnerProductSpace.toDualMap ℝ (Ei i)
          ((∇ f z) i) := by
      exact hgradHasFDerivAt.unique
        ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Theorem_14_5.0.alternatingMinimizationCoordinateUpdateHasFDerivAt")
          (f := f)
          (g := g)
          hmodel
          hzInterior
          i)
    exact (InnerProductSpace.toDualMap ℝ (Ei i)).injective hdual
  have hnegDual :
      (-InnerProductSpace.toDual ℝ (Ei i)
          (∇ (fun yi : Ei i ↦ f (Function.update z i yi)) (z i)) :
          Module.Dual ℝ (Ei i)) =
        InnerProductSpace.toDualMap ℝ (Ei i) (-((∇ f z) i)) := by
    -- Rewrite the stationary dual vector into the Euclidean block-gradient spelling.
    ext d
    simp [InnerProductSpace.toDual_apply_eq_toDualMap_apply, hupdateGradient]
  rw [mem_innerProductSubdifferential_iff]
  simpa only [alternating_minimization_block_objective_base_apply, Function.toEReal,
    Function.comp_def, EReal.toReal_coe, hnegDual] using! hstationary.2

/- Helper for Theorem 14.5: a convex differentiable real-valued function on the whole product
space satisfies the first-order support inequality at the chosen base point. -/
end
