/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.Distributions.Dirichlet
public import ReasLib.Probability.Distributions.StickBreaking
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
# Finite Dirichlet stick-breaking

For a positive shape vector, each independent beta break has first shape
equal to the current coordinate and second shape equal to the sum of the
remaining coordinates. Each break takes a fraction of the remaining stick,
and a terminal break of one assigns the entire remainder to the final
coordinate. The vector of resulting weights has the Dirichlet law with
the given shape vector.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 24.
-/

public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ProbabilityTheory

/-- The sum of the parameters strictly following the `i`th stick-breaking factor. -/
@[expose] def dirichletStickBreakingTailSum {n : ℕ} (θ : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ i.castSucc < j), θ j

/-- Each tail parameter sum contains the next strictly positive
coordinate, hence is itself strictly positive. -/
theorem dirichletStickBreakingTailSum_pos {n : ℕ} {θ : Fin (n + 1) → ℝ}
    (hθ : ∀ i : Fin (n + 1), 0 < θ i) (i : Fin n) :
    0 < dirichletStickBreakingTailSum θ i := by
  -- Proof comment: the tail block contains the immediate successor coordinate `i.succ`.
  have hle : θ i.succ ≤ dirichletStickBreakingTailSum θ i := by
    unfold dirichletStickBreakingTailSum
    exact Finset.single_le_sum (f := θ) (by
      intro j hj
      exact le_of_lt (hθ j)) (by
      simp [Fin.castSucc_lt_succ_iff])
  exact lt_of_lt_of_le (hθ i.succ) hle

/-- The initial tail sum is the sum of the remaining coordinates. -/
private theorem dirichletStickBreakingTailSum_zero {m : ℕ} (θ : Fin (m + 2) → ℝ) :
    dirichletStickBreakingTailSum θ 0 = ∑ i : Fin (m + 1), θ i.succ := by
  -- Proof comment: filtering out the initial index leaves exactly the successor coordinates.
  unfold dirichletStickBreakingTailSum
  have hfilter :
      Finset.univ.filter (fun j : Fin (m + 2) ↦ (0 : Fin (m + 1)).castSucc < j) =
        (Finset.univ : Finset (Fin (m + 1))).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro j
      simp
  rw [hfilter, Finset.sum_map]
  simp

/-- Tail sums for the shifted parameter vector agree with the
corresponding shifted tail sums of the original parameter vector. -/
private theorem dirichletStickBreakingTailSum_succ {m : ℕ} (η : Fin (m + 2) → ℝ) (i : Fin m) :
    dirichletStickBreakingTailSum (fun j : Fin (m + 1) ↦ η j.succ) i =
      dirichletStickBreakingTailSum η i.succ := by
  -- Proof comment: the shifted tail block is indexed by the same successor coordinates on both
  -- sides.
  unfold dirichletStickBreakingTailSum
  have hfilter :
      (Finset.univ.filter (fun j : Fin (m + 1) ↦ i.castSucc < j)).map
          ⟨Fin.succ, Fin.succ_injective _⟩ =
        Finset.univ.filter (fun j : Fin (m + 2) ↦ i.succ.castSucc < j) := by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro j
      simp
  have hsum :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i.castSucc < j), η j.succ) =
        Finset.sum
          ((Finset.univ.filter (fun j : Fin (m + 1) ↦ i.castSucc < j)).map
            ⟨Fin.succ, Fin.succ_injective _⟩)
          η := by
    rw [Finset.sum_map]
    simp
  rw [hsum, hfilter]

/-- Splitting off the head Beta coordinate factors the Beta-product
source into the tail Beta product together with the head Beta marginal. -/
private theorem map_piBeta_split_head_eq_prod {m : ℕ} {η : Fin (m + 2) → ℝ}
    (hη : ∀ i : Fin (m + 2), 0 < η i) :
    ((Measure.pi fun i : Fin (m + 1) ↦ betaMeasure (η i.castSucc) (dirichletStickBreakingTailSum η i)).map
      (fun x ↦ ((fun i : Fin m ↦ x i.succ), x 0))) =
      (Measure.pi fun i : Fin m ↦
        betaMeasure ((fun j : Fin (m + 1) ↦ η j.succ) i.castSucc)
          (dirichletStickBreakingTailSum (fun j : Fin (m + 1) ↦ η j.succ) i)).prod
        (betaMeasure (η 0) (∑ i : Fin (m + 1), η i.succ)) := by
  let μ : Fin (m + 1) → Measure ℝ :=
    fun i ↦ betaMeasure (η i.castSucc) (dirichletStickBreakingTailSum η i)
  let splitHead : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ :=
    fun x ↦ (Fin.tail x, x 0)
  let factors (i : Fin (m + 1)) : ProbabilityMeasure ℝ :=
    ⟨μ i, isProbabilityMeasureBeta (hη i.castSucc) (dirichletStickBreakingTailSum_pos hη i)⟩
  let tail := ProbabilityMeasure.pi fun i : Fin m ↦ factors (Fin.succAbove 0 i)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hMapEq :
      (Measure.pi μ).map e =
        (μ 0).prod (Measure.pi fun i : Fin m ↦ μ (Fin.succAbove 0 i)) :=
    (@measurePreserving_piFinSuccAbove m (fun _ ↦ ℝ) _
      (fun i ↦ (factors i : Measure ℝ)) (fun i ↦ inferInstance) 0).map_eq
  have hSplitHead : splitHead = Prod.swap ∘ e := by
    -- Proof comment: `piFinSuccAbove` at `0` exposes the head coordinate first, so one swap puts
    -- the tail block in front.
    funext x
    ext i
    · simp [splitHead, Function.comp, e]
    · simp [splitHead, Function.comp, e]
  -- Proof comment: factor the Beta product through `piFinSuccAbove` and rewrite the shifted tail
  -- parameters once, outside the later induction.
  calc
    ((Measure.pi fun i : Fin (m + 1) ↦ betaMeasure (η i.castSucc) (dirichletStickBreakingTailSum η i)).map
        splitHead)
        = (((Measure.pi μ).map e).map Prod.swap) := by
            rw [hSplitHead, Measure.map_map measurable_swap e.measurable]
    _ = (((μ 0).prod (Measure.pi fun i : Fin m ↦ μ (Fin.succAbove 0 i))).map Prod.swap) := by
          rw [hMapEq]
    _ = (Measure.pi fun i : Fin m ↦ μ (Fin.succAbove 0 i)).prod (μ 0) := by
          simpa only [tail, ProbabilityMeasure.toMeasure_pi, factors, ProbabilityMeasure.coe_mk]
            using (Measure.prod_swap (μ := (factors 0 : Measure ℝ))
              (ν := (tail : Measure (Fin m → ℝ))))
    _ = (Measure.pi fun i : Fin m ↦
          betaMeasure ((fun j : Fin (m + 1) ↦ η j.succ) i.castSucc)
            (dirichletStickBreakingTailSum (fun j : Fin (m + 1) ↦ η j.succ) i)).prod
          (betaMeasure (η 0) (∑ i : Fin (m + 1), η i.succ)) := by
          simp [μ, dirichletStickBreakingTailSum_zero, dirichletStickBreakingTailSum_succ, Fin.zero_succAbove]

private theorem measurable_finiteStickBreaking_appendTerminalOne {n : ℕ} :
    Measurable (fun v : Fin n → ℝ ↦ finiteStickBreaking (appendTerminalOne v)) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  simp only [finiteStickBreaking_apply]
  exact (Finset.measurable_prod _ fun j _ ↦
    measurable_const.sub ((measurable_pi_apply j).comp measurable_appendTerminalOne)).mul
    ((measurable_pi_apply i).comp measurable_appendTerminalOne)

/-- For a positive shape vector, the product of Beta laws with shapes given by each break's
coordinate and the sum of the subsequent coordinates pushes forward to the corresponding
Dirichlet law under finite stick breaking with a terminal break of `1`. -/
theorem map_finiteStickBreaking_piBeta_eq_dirichletVectorMeasure
    {n : ℕ} {θ : Fin (n + 1) → ℝ} (hθ : ∀ i : Fin (n + 1), 0 < θ i) :
    Measure.map
      (fun v ↦ finiteStickBreaking (appendTerminalOne v))
      (Measure.pi fun i : Fin n ↦ betaMeasure (θ i.castSucc) (dirichletStickBreakingTailSum θ i)) =
      dirichletVectorMeasure θ := by
  induction n with
  | zero =>
      let source : Measure (Fin 0 → ℝ) :=
        Measure.pi fun i : Fin 0 ↦ betaMeasure (θ i.castSucc) (dirichletStickBreakingTailSum θ i)
      let constOne : Fin 1 → ℝ := fun _ ↦ 1
      have hconst :
          (fun v : Fin 0 → ℝ ↦ finiteStickBreaking (appendTerminalOne v)) =
            fun _ : Fin 0 → ℝ ↦ constOne := by
        funext v i
        fin_cases i
        rw [finiteStickBreaking_apply]
        simp [constOne]
        change Fin.lastCases (1 : ℝ) v (Fin.last 0) = (1 : ℝ)
        rw [Fin.lastCases_last]
      calc
        Measure.map
            (fun v ↦ finiteStickBreaking (appendTerminalOne v))
            (Measure.pi fun i : Fin 0 ↦ betaMeasure (θ i.castSucc) (dirichletStickBreakingTailSum θ i))
          = Measure.map (fun _ : Fin 0 → ℝ ↦ constOne) source := by
              simp [source, hconst]
        _ = Measure.dirac constOne := by
              rw [Measure.map_const]
              simp [source]
        _ = dirichletVectorMeasure θ := by
              simpa [constOne] using (dirichletVectorMeasure_finOne_eq_dirac (η := θ) hθ).symm
  | succ m ih =>
      let splitHead : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ :=
        fun x ↦ ((fun i : Fin m ↦ x i.succ), x 0)
      let tailMap : (Fin m → ℝ) → Fin (m + 1) → ℝ :=
        fun v ↦ finiteStickBreaking (appendTerminalOne v)
      let recurseAssemble : (Fin m → ℝ) × ℝ → Fin (m + 2) → ℝ :=
        fun p ↦ Fin.cons p.2 (fun i ↦ (1 - p.2) * tailMap p.1 i)
      let assemble : (Fin (m + 1) → ℝ) × ℝ → Fin (m + 2) → ℝ :=
        fun p ↦ Fin.cons p.2 (fun i ↦ (1 - p.2) * p.1 i)
      let sourceTail : Measure (Fin m → ℝ) :=
        Measure.pi fun i : Fin m ↦
          betaMeasure ((fun j : Fin (m + 1) ↦ θ j.succ) i.castSucc)
            (dirichletStickBreakingTailSum (fun j : Fin (m + 1) ↦ θ j.succ) i)
      let sourceHead : Measure ℝ := betaMeasure (θ 0) (∑ i : Fin (m + 1), θ i.succ)
      have hsourceHead_pos : 0 < ∑ i : Fin (m + 1), θ i.succ := by
        rw [← dirichletStickBreakingTailSum_zero θ]
        exact dirichletStickBreakingTailSum_pos hθ 0
      let tail := ProbabilityMeasure.pi fun i : Fin m ↦
        (⟨betaMeasure (θ i.castSucc.succ)
            (dirichletStickBreakingTailSum (fun j : Fin (m + 1) ↦ θ j.succ) i),
          isProbabilityMeasureBeta (hθ i.castSucc.succ)
            (dirichletStickBreakingTailSum_pos (fun j ↦ hθ j.succ) i)⟩ : ProbabilityMeasure ℝ)
      let head : ProbabilityMeasure ℝ :=
        ⟨sourceHead, isProbabilityMeasureBeta (hθ 0) hsourceHead_pos⟩
      have hsplit_meas : Measurable splitHead := by
        fun_prop
      have htailMap_meas : Measurable tailMap := measurable_finiteStickBreaking_appendTerminalOne
      have hassemble_meas : Measurable assemble := by
        refine measurable_pi_lambda _ ?_
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa [assemble] using measurable_snd
        · intro j
          simp only [assemble, Fin.cons_succ]
          exact (measurable_const.sub measurable_snd).mul
            ((measurable_pi_apply j).comp measurable_fst)
      have hrecurseAssemble_meas : Measurable recurseAssemble := by
        refine measurable_pi_lambda _ ?_
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa [recurseAssemble] using measurable_snd
        · intro j
          simp only [recurseAssemble, Fin.cons_succ]
          exact (measurable_const.sub measurable_snd).mul
            ((measurable_pi_apply j).comp (htailMap_meas.comp measurable_fst))
      have hrec :
          (fun v : Fin (m + 1) → ℝ ↦ finiteStickBreaking (appendTerminalOne v)) =
            recurseAssemble ∘ splitHead := by
        funext v
        simpa [splitHead, recurseAssemble, tailMap] using finiteStickBreaking_appendTerminalOne_cons (v := v)
      calc
        Measure.map
            (fun v ↦ finiteStickBreaking (appendTerminalOne v))
            (Measure.pi fun i : Fin (m + 1) ↦ betaMeasure (θ i.castSucc) (dirichletStickBreakingTailSum θ i))
          = Measure.map recurseAssemble
              (((Measure.pi fun i : Fin (m + 1) ↦
                betaMeasure (θ i.castSucc) (dirichletStickBreakingTailSum θ i))).map splitHead) := by
                  rw [hrec, Measure.map_map hrecurseAssemble_meas hsplit_meas]
        _ = Measure.map recurseAssemble (sourceTail.prod sourceHead) := by
              exact congrArg (Measure.map recurseAssemble)
                (map_piBeta_split_head_eq_prod (η := θ) hθ)
        _ = Measure.map assemble
              (Measure.map (Prod.map tailMap id) (sourceTail.prod sourceHead)) := by
                rw [show recurseAssemble = assemble ∘ Prod.map tailMap id by
                  funext p
                  rfl,
                  Measure.map_map hassemble_meas (htailMap_meas.prodMap measurable_id)]
        _ = Measure.map assemble ((Measure.map tailMap sourceTail).prod (Measure.map id sourceHead)) := by
              simpa only [tail, ProbabilityMeasure.toMeasure_pi, head, ProbabilityMeasure.coe_mk,
                sourceTail] using congrArg (Measure.map assemble)
                  (Measure.map_prod_map (tail : Measure (Fin m → ℝ)) (head : Measure ℝ)
                    htailMap_meas measurable_id).symm
        _ = Measure.map assemble ((dirichletVectorMeasure fun i : Fin (m + 1) ↦ θ i.succ).prod sourceHead) := by
              rw [ih (θ := fun i : Fin (m + 1) ↦ θ i.succ) (hθ := fun i ↦ hθ i.succ), Measure.map_id]
        _ = Measure.map assemble
              ((dirichletVectorMeasure fun i : Fin (m + 1) ↦ θ i.succ).prod
                (betaMeasure (θ 0) (∑ i : Fin (m + 1), θ i.succ))) := by
              simp [sourceHead]
        _ = dirichletVectorMeasure θ := by
              simpa [assemble] using map_dirichletTailBeta_eq_dirichletVectorMeasure (η := θ) hθ

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Independent Beta breaks with first shape `θ i.castSucc` and second shape the sum of
the subsequent coordinates of the positive shape vector `θ` give the Dirichlet law with shapes
`θ` after adjoining a terminal break of `1` and applying finite stick breaking. -/
theorem hasLaw_finiteStickBreaking_dirichletVectorMeasure
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (θ : Fin (n + 1) → ℝ)
    (hθ : ∀ i : Fin (n + 1), 0 < θ i) {V : Fin n → Ω → ℝ}
    (hV_indep : iIndepFun V P)
    (hV_law : ∀ i : Fin n,
      HasLaw (V i) (betaMeasure (θ i.castSucc) (dirichletStickBreakingTailSum θ i)) P) :
    HasLaw
      (fun ω ↦ finiteStickBreaking (appendTerminalOne (fun i : Fin n ↦ V i ω)))
      (dirichletVectorMeasure θ) P := by
  have hInput :
      HasLaw
        (fun ω i ↦ V i ω)
        (Measure.pi fun i : Fin n ↦ betaMeasure (θ i.castSucc) (dirichletStickBreakingTailSum θ i))
        P := by
    refine ⟨aemeasurable_pi_lambda _ fun i ↦ (hV_law i).aemeasurable, ?_⟩
    -- Proof comment: independence identifies the whole Beta input vector with the product of its
    -- one-dimensional coordinate laws.
    rw [show
        P.map (fun ω i ↦ V i ω) = Measure.pi fun i : Fin n ↦ P.map (V i) by
          simpa using
            (iIndepFun_iff_map_fun_eq_pi_map
              (μ := P) (f := fun i ↦ V i) (fun i ↦ (hV_law i).aemeasurable)).1 hV_indep]
    congr 1
    funext i
    exact (hV_law i).map_eq
  have hSource :
      HasLaw
        (fun v ↦ finiteStickBreaking (appendTerminalOne v))
        (dirichletVectorMeasure θ)
        (Measure.pi fun i : Fin n ↦ betaMeasure (θ i.castSucc) (dirichletStickBreakingTailSum θ i)) := by
    exact ⟨measurable_finiteStickBreaking_appendTerminalOne.aemeasurable,
      map_finiteStickBreaking_piBeta_eq_dirichletVectorMeasure hθ⟩
  -- Proof comment: compose the canonical source law with the identified law of the actual Beta
  -- input vector.
  exact hSource.comp hInput

end ProbabilityTheory
