/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Process.Closure
public import ReasLib.Analysis.Convex.Process.IndicatorAdjoint

/-!
# Adjoints of sums of convex processes

If the intrinsic interiors of two convex process domains intersect, the adjoint of
their sum is the pointwise Minkowski sum of the adjoint fibers. This sum rule holds
for both the supremum and infimum orientations.

If the primal processes are closed and the intrinsic interiors of their adjoint
domains intersect, their primal sum is closed. Its adjoint graph is the closure of
the graph of the pointwise sum of the adjoints.
-/

@[expose] public section

open scoped Pointwise

namespace ConvexProcess

private lemma adjointAdd_infimum_of_supremum {m n : ℕ}
    (A₁ A₂ : ConvexProcess m n)
    (hSup :
      (adjointCoordOriented ConvexSetOrientation.supremum (ConvexProcess.add A₁ A₂)).toSetValued =
        fun xStar ↦
          (adjointCoordOriented ConvexSetOrientation.supremum A₁).toSetValued xStar +
            (adjointCoordOriented ConvexSetOrientation.supremum A₂).toSetValued xStar) :
    (adjointCoordOriented ConvexSetOrientation.infimum (ConvexProcess.add A₁ A₂)).toSetValued =
      fun xStar ↦
        (adjointCoordOriented ConvexSetOrientation.infimum A₁).toSetValued xStar +
          (adjointCoordOriented ConvexSetOrientation.infimum A₂).toSetValued xStar := by
  funext xStar
  apply Set.Subset.antisymm
  · intro uStar huStar
    have hNeg :
        -uStar ∈
          (adjointCoordOriented ConvexSetOrientation.supremum
            (ConvexProcess.add A₁ A₂)).toSetValued (-xStar) :=
      (mem_adjointCoordOriented_infimum_iff_neg
        (ConvexProcess.add A₁ A₂) xStar uStar).1 huStar
    have hSupNeg :
        (adjointCoordOriented ConvexSetOrientation.supremum
          (ConvexProcess.add A₁ A₂)).toSetValued (-xStar) =
          (adjointCoordOriented ConvexSetOrientation.supremum A₁).toSetValued (-xStar) +
            (adjointCoordOriented ConvexSetOrientation.supremum A₂).toSetValued (-xStar) :=
      congrFun hSup (-xStar)
    rw [hSupNeg] at hNeg
    rcases Set.mem_add.1 hNeg with ⟨uStar₁, huStar₁, uStar₂, huStar₂, hSum⟩
    have huStar₁Inf :
        -uStar₁ ∈ (adjointCoordOriented ConvexSetOrientation.infimum A₁).toSetValued xStar :=
      (mem_adjointCoordOriented_infimum_iff_neg
        A₁ xStar (-uStar₁)).2 (by simpa using huStar₁)
    have huStar₂Inf :
        -uStar₂ ∈ (adjointCoordOriented ConvexSetOrientation.infimum A₂).toSetValued xStar :=
      (mem_adjointCoordOriented_infimum_iff_neg
        A₂ xStar (-uStar₂)).2 (by simpa using huStar₂)
    have hSumInf : (-uStar₁) + (-uStar₂) = uStar := by
      simpa [add_comm, add_left_comm, add_assoc] using congrArg Neg.neg hSum
    exact Set.mem_add.2 ⟨-uStar₁, huStar₁Inf, -uStar₂, huStar₂Inf, hSumInf⟩
  · intro uStar huStar
    rcases Set.mem_add.1 huStar with ⟨uStar₁, huStar₁, uStar₂, huStar₂, hSum⟩
    have huStar₁Sup :
        -uStar₁ ∈ (adjointCoordOriented ConvexSetOrientation.supremum A₁).toSetValued (-xStar) :=
      (mem_adjointCoordOriented_infimum_iff_neg
        A₁ xStar uStar₁).1 huStar₁
    have huStar₂Sup :
        -uStar₂ ∈ (adjointCoordOriented ConvexSetOrientation.supremum A₂).toSetValued (-xStar) :=
      (mem_adjointCoordOriented_infimum_iff_neg
        A₂ xStar uStar₂).1 huStar₂
    have hSumSup : (-uStar₁) + (-uStar₂) = -uStar := by
      simpa [add_comm, add_left_comm, add_assoc] using congrArg Neg.neg hSum
    have hNeg :
        -uStar ∈
          (adjointCoordOriented ConvexSetOrientation.supremum
            (ConvexProcess.add A₁ A₂)).toSetValued (-xStar) := by
      rw [hSup]
      exact Set.mem_add.2 ⟨-uStar₁, huStar₁Sup, -uStar₂, huStar₂Sup, hSumSup⟩
    exact
      (mem_adjointCoordOriented_infimum_iff_neg
        (ConvexProcess.add A₁ A₂) xStar uStar).2 hNeg

private lemma adjointAdd_supremum_subset_of_indicator_eq {m n : ℕ}
    (A₁ A₂ : ConvexProcess m n)
    (hIndicatorAdjoint :
      Bifunction.adjointCoord (ConvexProcess.indicatorBifunction (ConvexProcess.add A₁ A₂)) =
        Bifunction.supConvolutionInSecond
          (Bifunction.adjointCoord (ConvexProcess.indicatorBifunction A₁))
          (Bifunction.adjointCoord (ConvexProcess.indicatorBifunction A₂))) :
    ∀ xStar uStar,
      uStar ∈ (adjointCoordOriented ConvexSetOrientation.supremum (ConvexProcess.add A₁ A₂)).toSetValued xStar →
        uStar ∈
          ((adjointCoordOriented ConvexSetOrientation.supremum A₁).toSetValued xStar) +
            ((adjointCoordOriented ConvexSetOrientation.supremum A₂).toSetValued xStar) := by
  classical
  intro xStar uStar huStar
  have hPoint := congrFun (congrFun hIndicatorAdjoint xStar) uStar
  have hRightZero :
      Bifunction.supConvolutionInSecond
          (Bifunction.adjointCoord (ConvexProcess.indicatorBifunction A₁))
          (Bifunction.adjointCoord (ConvexProcess.indicatorBifunction A₂))
          xStar uStar = 0 := by
    rw [← hPoint,
      adjointCoord_indicator_eq_negIndicator]
    simp [negIndicatorEReal, huStar]
  by_contra hNotMem
  have hAllBot : ∀ v : Fin m → ℝ,
      EReal.concaveAdd
          (Bifunction.adjointCoord (ConvexProcess.indicatorBifunction A₁)
            xStar (uStar - v))
          (Bifunction.adjointCoord (ConvexProcess.indicatorBifunction A₂) xStar v) = ⊥ := by
    intro v
    by_cases h₁ :
        (uStar - v) ∈
          (adjointCoordOriented ConvexSetOrientation.supremum A₁).toSetValued xStar
    · have h₂ :
          v ∉ (adjointCoordOriented ConvexSetOrientation.supremum A₂).toSetValued xStar := by
        intro hv
        exact hNotMem
          (Set.mem_add.2 ⟨uStar - v, h₁, v, hv, sub_add_cancel uStar v⟩)
      rw [adjointCoord_indicator_eq_negIndicator,
        adjointCoord_indicator_eq_negIndicator]
      simp [negIndicatorEReal, h₁, h₂, EReal.concaveAdd]
    · rw [adjointCoord_indicator_eq_negIndicator,
        adjointCoord_indicator_eq_negIndicator]
      by_cases h₂ :
          v ∈ (adjointCoordOriented ConvexSetOrientation.supremum A₂).toSetValued xStar
      · simp [negIndicatorEReal, h₁, h₂, EReal.concaveAdd]
      · simp [negIndicatorEReal, h₁, h₂, EReal.concaveAdd]
  rw [Bifunction.supConvolutionInSecond, ERealConvex.supConvolution] at hRightZero
  simp only [hAllBot, iSup_const] at hRightZero
  simp at hRightZero

private lemma adjointAdd_supremum_of_ri {m n : ℕ}
    (A₁ A₂ : ConvexProcess m n)
    (hri : Set.Nonempty (intrinsicInterior ℝ A₁.dom ∩ intrinsicInterior ℝ A₂.dom)) :
    (adjointCoordOriented ConvexSetOrientation.supremum (ConvexProcess.add A₁ A₂)).toSetValued =
      fun xStar ↦
        (adjointCoordOriented ConvexSetOrientation.supremum A₁).toSetValued xStar +
          (adjointCoordOriented ConvexSetOrientation.supremum A₂).toSetValued xStar := by
  have hIndicatorAdjoint :
      Bifunction.adjointCoord (ConvexProcess.indicatorBifunction (ConvexProcess.add A₁ A₂)) =
        Bifunction.supConvolutionInSecond
          (Bifunction.adjointCoord (ConvexProcess.indicatorBifunction A₁))
          (Bifunction.adjointCoord (ConvexProcess.indicatorBifunction A₂)) :=
    adjointCoord_indicator_add A₁ A₂ hri
  funext xStar
  ext uStar
  constructor
  · intro huStar
    exact
      adjointAdd_supremum_subset_of_indicator_eq
        A₁ A₂ hIndicatorAdjoint xStar uStar huStar
  · intro huSum
    exact add_adjointCoordOriented_subset .supremum A₁ A₂ xStar huSum

/-- The adjoint of a sum is the pointwise sum of adjoints when the relative interiors
of the two process domains intersect. -/
theorem adjointCoordOriented_add_of_ri {m n : ℕ}
    (o : ConvexSetOrientation) (A₁ A₂ : ConvexProcess m n)
    (hri : Set.Nonempty (intrinsicInterior ℝ A₁.dom ∩ intrinsicInterior ℝ A₂.dom)) :
    (adjointCoordOriented o (ConvexProcess.add A₁ A₂)).toSetValued =
      fun xStar ↦
        (adjointCoordOriented o A₁).toSetValued xStar + (adjointCoordOriented o A₂).toSetValued xStar := by
  cases o
  · exact adjointAdd_supremum_of_ri A₁ A₂ hri
  · exact
      adjointAdd_infimum_of_supremum A₁ A₂
        (adjointAdd_supremum_of_ri A₁ A₂ hri)

/-- When the summands are closed and the relative interiors of their adjoint
domains intersect, the primal sum is closed and its adjoint graph is the closure
of the fiberwise sum of the adjoint graphs over their common input. -/
theorem closed_add_and_graph_adjointAdd_of_dual_ri {m n : ℕ}
    (o : ConvexSetOrientation) (A B : ConvexProcess m n) (hA : A.IsClosed) (hB : B.IsClosed)
    (hri : (intrinsicInterior ℝ (SetValuedOperator.dom (adjointCoordOriented o A).toSetValued) ∩
      intrinsicInterior ℝ (SetValuedOperator.dom (adjointCoordOriented o B).toSetValued)).Nonempty) :
    (A.add B).IsClosed ∧
      SetValuedOperator.graph (adjointCoordOriented o (A.add B)).toSetValued =
        closure (SetValuedOperator.graph fun q ↦
          (adjointCoordOriented o A).toSetValued q + (adjointCoordOriented o B).toSetValued q) := by
  let A' := adjointCoordProcess o A
  let B' := adjointCoordProcess o B
  let C := A'.add B'
  have hri' : (intrinsicInterior ℝ A'.dom ∩ intrinsicInterior ℝ B'.dom).Nonempty := hri
  have hDual : (adjointCoordOriented o.opposite C).toSetValued = (A.add B).toSetValued := by
    change (adjointCoordOriented o.opposite (A'.add B')).toSetValued = _
    rw [adjointCoordOriented_add_of_ri o.opposite A' B' hri']
    have hA' : (adjointCoordOriented o.opposite A').toSetValued = A.toSetValued :=
      adjointCoordProcess_opposite_adjoint_eq_self o A hA
    have hB' : (adjointCoordOriented o.opposite B').toSetValued = B.toSetValued :=
      adjointCoordProcess_opposite_adjoint_eq_self o B hB
    rw [hA', hB']
    exact (add_toSetValued A B).symm
  have hClosed : _root_.IsClosed (SetValuedOperator.graph (A.add B).toSetValued) :=
    hDual ▸ isClosed_graph_adjointCoordOriented o.opposite C
  have hProcess : adjointCoordProcess o.opposite C = A.add B :=
    ext_toSetValued (A := adjointCoordProcess o.opposite C) (B := A.add B) hDual
  have hBipolar := adjointCoordProcess_opposite_adjoint_eq_cl o.opposite C
  rw [ConvexSetOrientation.opposite_opposite, hProcess] at hBipolar
  refine ⟨(isClosed_graph_iff (A.add B)).1 hClosed, ?_⟩
  rw [hBipolar, graph_cl]
  exact congrArg (fun F ↦ closure (SetValuedOperator.graph F)) (add_toSetValued A' B')

/-- The primal and dual relative-interior qualifications for the oriented adjoint of a sum. -/
theorem adjointCoordOriented_add_spec {m n : ℕ} (o : ConvexSetOrientation) (A₁ A₂ : ConvexProcess m n) :
    (Set.Nonempty (intrinsicInterior ℝ A₁.dom ∩ intrinsicInterior ℝ A₂.dom) →
        (adjointCoordOriented o (ConvexProcess.add A₁ A₂)).toSetValued =
          fun xStar ↦
            (adjointCoordOriented o A₁).toSetValued xStar + (adjointCoordOriented o A₂).toSetValued xStar) ∧
      (A₁.IsClosed →
          A₂.IsClosed →
            Set.Nonempty
                (intrinsicInterior ℝ (SetValuedOperator.dom (adjointCoordOriented o A₁).toSetValued) ∩
                  intrinsicInterior ℝ (SetValuedOperator.dom (adjointCoordOriented o A₂).toSetValued)) →
              (ConvexProcess.add A₁ A₂).IsClosed ∧
                SetValuedOperator.graph ((adjointCoordOriented o (ConvexProcess.add A₁ A₂)).toSetValued) =
                  closure
                    (SetValuedOperator.graph fun xStar ↦
                      (adjointCoordOriented o A₁).toSetValued xStar +
                        (adjointCoordOriented o A₂).toSetValued xStar)) := by
  exact ⟨adjointCoordOriented_add_of_ri o A₁ A₂,
    closed_add_and_graph_adjointAdd_of_dual_ri o A₁ A₂⟩

end ConvexProcess
