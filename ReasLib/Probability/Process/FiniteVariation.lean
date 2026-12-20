/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import ReasLib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Tactic.Ring

/-!
# Variation of continuous paths

For a continuous real path on nonnegative time, `ContinuousMap.variationProcess`
records the total variation accumulated from zero. The module characterizes
locally bounded variation by finiteness on every initial interval and proves
continuity of the variation process under that condition. It also describes
the submodules of paths with bounded or locally bounded variation and gives
the decomposition of a locally bounded variation path into a difference of
two continuous nondecreasing paths.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

public section

open Set

/-- The real first-variation process of a continuous real-valued path on `[0, ∞)` is its signed
variation from time zero. It uses the `ENNReal.toReal` convention at infinite variation. -/
@[expose] noncomputable def ContinuousMap.variationProcess (G : ContinuousMap NNReal ℝ) :
    NNReal → ℝ :=
  variationOnFromTo G univ 0

/-- At time `t`, the first-variation process is the extended total variation on `[0, t]`
converted to a real number. -/
theorem ContinuousMap.variationProcess_apply (G : ContinuousMap NNReal ℝ) (t : NNReal) :
    G.variationProcess t = (eVariationOn G (Icc 0 t)).toReal := by
  rw [ContinuousMap.variationProcess, variationOnFromTo.eq_of_le G univ
    (show (0 : NNReal) ≤ t from bot_le), univ_inter]

/-- A continuous real-valued path on `[0, ∞)` has locally bounded variation exactly when it has
finite total variation on every initial interval `[0, t]`. -/
theorem locallyBoundedVariationOn_univ_iff_forall_boundedVariationOn_Icc_zero
    (G : ContinuousMap NNReal ℝ) :
    LocallyBoundedVariationOn G univ ↔ ∀ t : NNReal, BoundedVariationOn G (Icc 0 t) := by
  constructor
  · intro hG t
    simpa only [univ_inter] using hG 0 t (mem_univ _) (mem_univ _)
  · intro hG a b _ _
    rw [univ_inter]
    exact (hG b).mono fun _ hx ↦ ⟨bot_le, hx.2⟩

/-- The first-variation process of a continuous real-valued path of locally bounded variation
is continuous on `[0, ∞)`. -/
theorem LocallyBoundedVariationOn.continuous_variationProcess {G : ContinuousMap NNReal ℝ}
    (hG : LocallyBoundedVariationOn G univ) : Continuous G.variationProcess := by
  rw [ContinuousMap.variationProcess, ← continuousOn_univ]
  exact hG.continuousOn_variationOnFromTo G.continuous.continuousOn (mem_univ 0)

/-- The real vector space of continuous real-valued paths on `[0, ∞)` with locally bounded
variation, with pointwise addition and scalar multiplication. -/
@[expose] def continuousVariationSubmodule : Submodule ℝ (ContinuousMap NNReal ℝ) where
  carrier := {G | LocallyBoundedVariationOn G univ}
  zero_mem' := by
    intro a b _ _
    rw [BoundedVariationOn, eVariationOn.constant_on (f := (0 : ContinuousMap NNReal ℝ))
      (s := univ ∩ Icc a b)]
    · simp
    · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
      rfl
  add_mem' := by
    intro G H hG hH a b ha hb
    change BoundedVariationOn (fun t ↦ G t + H t) (univ ∩ Icc a b)
    have hprod := (hG a b ha hb).prod (hH a b ha hb)
    exact lipschitzWith_lipschitz_const_add_edist.comp_boundedVariationOn hprod
  smul_mem' := by
    intro c G hG
    change LocallyBoundedVariationOn (fun t ↦ c • G t) univ
    exact (lipschitzWith_smul c).comp_locallyBoundedVariationOn hG

/-- A continuous real-valued path belongs to the finite-variation submodule exactly when it has
locally bounded variation on `[0, ∞)`. -/
theorem mem_continuousVariationSubmodule_iff (G : ContinuousMap NNReal ℝ) :
    G ∈ continuousVariationSubmodule ↔ LocallyBoundedVariationOn G univ :=
  Iff.rfl

/-- The real submodule of continuous real-valued paths with finite total variation on
the whole time axis `[0, ∞)`, with pointwise addition and scalar multiplication. -/
@[expose] def ContinuousMap.boundedVariationSubmodule : Submodule ℝ (ContinuousMap NNReal ℝ) where
  carrier := {F | BoundedVariationOn F univ}
  zero_mem' := by
    change BoundedVariationOn (0 : ContinuousMap NNReal ℝ) univ
    rw [BoundedVariationOn, eVariationOn.constant_on]
    · simp
    · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
      rfl
  add_mem' := by
    intro F G hF hG
    change BoundedVariationOn F univ at hF
    change BoundedVariationOn G univ at hG
    change BoundedVariationOn (fun t ↦ F t + G t) univ
    exact lipschitzWith_lipschitz_const_add_edist.comp_boundedVariationOn (hF.prod hG)
  smul_mem' := by
    intro c F hF
    change BoundedVariationOn (fun t ↦ c • F t) univ
    exact (lipschitzWith_smul c).comp_boundedVariationOn hF

/-- A continuous real-valued path belongs to the bounded-variation submodule exactly when
its total variation on the whole time axis `[0, ∞)` is finite. -/
theorem ContinuousMap.mem_boundedVariationSubmodule_iff (F : ContinuousMap NNReal ℝ) :
    F ∈ boundedVariationSubmodule ↔ BoundedVariationOn F univ :=
  Iff.rfl

/-- Continuous real-valued paths with finite total variation on `[0, ∞)` form a submodule of
the continuous real-valued paths with locally bounded variation. -/
theorem ContinuousMap.boundedVariationSubmodule_le_continuousVariationSubmodule :
    boundedVariationSubmodule ≤ continuousVariationSubmodule := by
  intro F hF
  exact ((mem_boundedVariationSubmodule_iff F).1 hF).locallyBoundedVariationOn

/-- The positive Jordan-variation part `G_t^+ = (V_t^1(G) + G_t) / 2`. -/
@[expose] noncomputable def ContinuousMap.positiveVariationPart (G : ContinuousMap NNReal ℝ) :
    NNReal → ℝ :=
  fun t ↦ (G.variationProcess t + G t) / 2

/-- The negative Jordan-variation part `G_t^- = (V_t^1(G) - G_t) / 2`. -/
@[expose] noncomputable def ContinuousMap.negativeVariationPart (G : ContinuousMap NNReal ℝ) :
    NNReal → ℝ :=
  fun t ↦ (G.variationProcess t - G t) / 2

/-- On a continuous real path of locally bounded variation, the absolute increment between
ordered times is bounded by the variation on that interval. -/
theorem LocallyBoundedVariationOn.abs_sub_le_variationOnFromTo
    {G : ContinuousMap NNReal ℝ} (hG : LocallyBoundedVariationOn G univ) {s t : NNReal} (hst : s ≤ t) :
    |G t - G s| ≤ variationOnFromTo G univ s t := by
  simpa only [variationOnFromTo.self, sub_zero] using
    variationOnFromTo.abs_sub_le_sub_of_le hG (a := s)
      (mem_univ s) (mem_univ s) (mem_univ t) hst

/-- The extended variation on `[s, t]` of a difference of two continuous monotone
paths is bounded by the sum of their increments. -/
theorem ContinuousMap.eVariationOn_Icc_sub_le_of_monotone
    {G Gplus Gminus : ContinuousMap NNReal ℝ} (hG : G = Gplus - Gminus)
    (hGplus_mono : Monotone Gplus) (hGminus_mono : Monotone Gminus) {s t : NNReal} (_hst : s ≤ t) :
    eVariationOn G (Icc s t) ≤
      ENNReal.ofReal ((Gplus t - Gplus s) + (Gminus t - Gminus s)) := by
  have hEqOn : EqOn G (fun x ↦ Gplus x - Gminus x) (Icc s t) := by
    intro x _
    exact congrArg (fun F : ContinuousMap NNReal ℝ ↦ F x) hG
  rw [eVariationOn.eq_of_eqOn hEqOn]
  -- Every partition increment of `Gplus - Gminus` is bounded by the sum of the
  -- nonnegative monotone increments of `Gplus` and `Gminus`, and those sums telescope.
  apply iSup_le
  rintro ⟨n, ⟨u, hu, us⟩⟩
  calc
    ∑ i ∈ Finset.range n, edist ((fun x ↦ Gplus x - Gminus x) (u (i + 1)))
        ((fun x ↦ Gplus x - Gminus x) (u i))
        ≤ ∑ i ∈ Finset.range n,
            ENNReal.ofReal
              ((Gplus (u (i + 1)) - Gplus (u i)) + (Gminus (u (i + 1)) - Gminus (u i))) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          have hplus_nonneg : 0 ≤ Gplus (u (i + 1)) - Gplus (u i) := by
            exact sub_nonneg_of_le (hGplus_mono (hu (Nat.le_succ i)))
          have hminus_nonneg : 0 ≤ Gminus (u (i + 1)) - Gminus (u i) := by
            exact sub_nonneg_of_le (hGminus_mono (hu (Nat.le_succ i)))
          rw [edist_dist, Real.dist_eq]
          refine ENNReal.ofReal_le_ofReal ?_
          let dplus := Gplus (u (i + 1)) - Gplus (u i)
          let dminus := Gminus (u (i + 1)) - Gminus (u i)
          have hdecomp :
              (fun x ↦ Gplus x - Gminus x) (u (i + 1)) -
                  (fun x ↦ Gplus x - Gminus x) (u i) =
                dplus + (-dminus) := by
            dsimp [dplus, dminus]
            ring
          rw [hdecomp]
          calc
            |dplus + (-dminus)| ≤ |dplus| + |-dminus| := abs_add_le _ _
            _ = dplus + dminus := by
              rw [abs_of_nonneg hplus_nonneg]
              rw [abs_of_nonpos (neg_nonpos.mpr hminus_nonneg)]
              ring
    _ = ENNReal.ofReal
          (∑ i ∈ Finset.range n,
            ((Gplus (u (i + 1)) - Gplus (u i)) + (Gminus (u (i + 1)) - Gminus (u i)))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro i hi
          exact add_nonneg
            (sub_nonneg_of_le (hGplus_mono (hu (Nat.le_succ i))))
            (sub_nonneg_of_le (hGminus_mono (hu (Nat.le_succ i))))
    _ = ENNReal.ofReal
          ((Gplus (u n) - Gplus (u 0)) + (Gminus (u n) - Gminus (u 0))) := by
          rw [Finset.sum_add_distrib, Finset.sum_range_sub fun i ↦ Gplus (u i),
            Finset.sum_range_sub fun i ↦ Gminus (u i)]
    _ ≤ ENNReal.ofReal ((Gplus t - Gplus s) + (Gminus t - Gminus s)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact add_le_add
            (sub_le_sub (hGplus_mono (us n).2) (hGplus_mono (us 0).1))
            (sub_le_sub (hGminus_mono (us n).2) (hGminus_mono (us 0).1))

/-- The real variation increment of a difference of two continuous monotone paths on
`[s, t]` is bounded by the sum of their increments. -/
theorem ContinuousMap.variationOnFromTo_sub_le_of_monotone
    {G Gplus Gminus : ContinuousMap NNReal ℝ} (hG : G = Gplus - Gminus)
    (hGplus_mono : Monotone Gplus) (hGminus_mono : Monotone Gminus) {s t : NNReal} (hst : s ≤ t) :
    variationOnFromTo G univ s t ≤
      (Gplus t - Gplus s) + (Gminus t - Gminus s) := by
  have hGplus_nonneg : 0 ≤ Gplus t - Gplus s := sub_nonneg_of_le (hGplus_mono hst)
  have hGminus_nonneg : 0 ≤ Gminus t - Gminus s := sub_nonneg_of_le (hGminus_mono hst)
  -- Rewrite the signed variation to total variation on `[s,t]` and transport the interval bound.
  rw [variationOnFromTo.eq_of_le G univ hst, Set.univ_inter]
  calc
    (eVariationOn G (Icc s t)).toReal ≤
        (ENNReal.ofReal ((Gplus t - Gplus s) + (Gminus t - Gminus s))).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (ContinuousMap.eVariationOn_Icc_sub_le_of_monotone hG hGplus_mono hGminus_mono hst)
    _ = (Gplus t - Gplus s) + (Gminus t - Gminus s) := by
      simp [add_nonneg hGplus_nonneg hGminus_nonneg]

/-- A difference of two continuous monotone increasing paths has locally bounded variation on
`[0, ∞)`. -/
theorem ContinuousMap.locallyBoundedVariationOn_of_sub_monotone
    {G Gplus Gminus : ContinuousMap NNReal ℝ} (hG : G = Gplus - Gminus)
    (hGplus_mono : Monotone Gplus) (hGminus_mono : Monotone Gminus) :
    LocallyBoundedVariationOn G univ := by
  -- The interval estimate above gives finite variation on every initial interval `[0, t]`.
  rw [locallyBoundedVariationOn_univ_iff_forall_boundedVariationOn_Icc_zero]
  intro t
  have hbound :=
    ContinuousMap.eVariationOn_Icc_sub_le_of_monotone hG hGplus_mono hGminus_mono (s := 0) (t := t) bot_le
  exact (hbound.trans_lt ENNReal.ofReal_lt_top).ne

/-- For a continuous path of locally bounded variation on `[0, ∞)`, the Jordan parts
`(V + G) / 2` and `(V - G) / 2` are both monotone, where `V` is its first variation. -/
theorem LocallyBoundedVariationOn.monotone_variationParts
    {G : ContinuousMap NNReal ℝ} (hG : LocallyBoundedVariationOn G univ) :
    Monotone (ContinuousMap.positiveVariationPart G) ∧ Monotone (ContinuousMap.negativeVariationPart G) := by
  constructor
  · intro s t hst
    exact div_le_div_of_nonneg_right
      (variationOnFromTo.add_self_monotoneOn hG (mem_univ 0)
        (mem_univ s) (mem_univ t) hst) (by norm_num)
  · intro s t hst
    exact div_le_div_of_nonneg_right
      (variationOnFromTo.sub_self_monotoneOn hG (mem_univ 0)
        (mem_univ s) (mem_univ t) hst) (by norm_num)

/-- The positive and negative variation parts reconstruct the original path by subtraction. -/
theorem ContinuousMap.positiveVariationPart_sub_negativeVariationPart (G : ContinuousMap NNReal ℝ) :
    ContinuousMap.positiveVariationPart G - ContinuousMap.negativeVariationPart G = G := by
  ext t
  -- Expanding the definitions makes the variation terms cancel directly.
  simp [ContinuousMap.positiveVariationPart, ContinuousMap.negativeVariationPart]
  ring
