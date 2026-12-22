/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomWalk.BoundaryConductance
public import ReasLib.Probability.RandomWalk.EffectiveResistance
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Set.Finite.Basic

/-!
# Rayleigh monotonicity and recurrence

Decreasing the edge conductances of a weighted network decreases its
effective conductance to infinity. Since recurrence is equivalent to
vanishing effective conductance to infinity, reducing weights preserves
recurrence of the associated walk.

The module also compares unit-conductance walks on a graph and on a subgraph
of an induced graph. Recurrence of the ambient walk implies recurrence of
the subgraph walk.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

universe u v w

namespace ProbabilityTheory

variable {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]
variable {Ω : Type v} [MeasurableSpace Ω]
variable {Ω' : Type w} [MeasurableSpace Ω']

/-- At a fixed cofinite target avoiding the start, the product of outgoing conductance and
escape probability is monotone in the weights of the realized walk. -/
private theorem cofiniteBoundaryConductance_mono_of_edgeWeights_le
    {p p' : E → E → ℝ≥0∞} {C C' : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    {P' : E → ProbabilityMeasure Ω'} {X' : ℕ → Ω' → E}
    [IsRandomWalkWithWeights p C] [IsRandomWalkWithWeights p' C']
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p' ^ n) P' X']
    (hCC' : ∀ x y : E, C' x y ≤ C x y)
    (x : E) {A : Set E} (hAfinite : Aᶜ.Finite) (hxA : x ∉ A) :
    conductance C' x * escapeToSetProbability P' X' x A ≤
      conductance C x * escapeToSetProbability P X x A := by
  classical
  -- Local instance justification (proof-local temporary data): The finite network argument needs an enumeration available only from the finite complement witness.
  let : Fintype {y : E // y ∉ A} := hAfinite.fintype
  let xA : {y : E // y ∉ A} := ⟨x, hxA⟩
  let A0 : Set ({y : E // y ∉ A} ⊕ Unit) := {Sum.inl xA}
  let A1 : Set ({y : E // y ∉ A} ⊕ Unit) := {Sum.inr ()}
  have hA0 : A0.Nonempty := ⟨Sum.inl xA, by simp [A0]⟩
  have hA1 : A1.Nonempty := ⟨Sum.inr (), by simp [A1]⟩
  have hdisj : Disjoint A0 A1 := by
    rw [Set.disjoint_singleton_right]
    simp [A0]
  rw [escapeConductance_eq_collapsedEffectiveConductance
    (p := p') (C := C') (P := P') (X := X') x hAfinite hxA]
  rw [escapeConductance_eq_collapsedEffectiveConductance
    (p := p) (C := C) (P := P) (X := X) x hAfinite hxA]
  exact
    ENNReal.ofReal_le_ofReal <|
      _root_.ProbabilityTheory.Dirichlet.effectiveConductance_mono
        (collapseConductance_symmetric A
          (inferInstance : IsRandomWalkWithWeights p C).symmetric)
        (collapseConductance_conductance_lt_top hAfinite
          (inferInstance : IsRandomWalkWithWeights p C).symmetric
          (inferInstance : IsRandomWalkWithWeights p C).conductance_lt_top)
        (collapseConductance_symmetric A
          (inferInstance : IsRandomWalkWithWeights p' C').symmetric)
        (collapseConductance_conductance_lt_top hAfinite
          (inferInstance : IsRandomWalkWithWeights p' C').symmetric
          (inferInstance : IsRandomWalkWithWeights p' C').conductance_lt_top)
        hA0 hA1 hdisj (collapseConductance_mono A hCC')

/-- For two realized weighted walks, pointwise smaller conductance weights give no larger
effective conductance to infinity at each state. -/
theorem effectiveConductanceToInfinity_mono
    {p p' : E → E → ℝ≥0∞} {C C' : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    {P' : E → ProbabilityMeasure Ω'} {X' : ℕ → Ω' → E}
    [IsRandomWalkWithWeights p C] [IsRandomWalkWithWeights p' C']
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p' ^ n) P' X']
    (hCC' : ∀ x y : E, C' x y ≤ C x y) (x : E) :
    effectiveConductanceToInfinity C' P' X' x ≤ effectiveConductanceToInfinity C P X x := by
  classical
  rw [effectiveConductanceToInfinity_eq_iInf_cofiniteTargets
    (C := C') (P := P') (X := X') x]
  rw [effectiveConductanceToInfinity_eq_iInf_cofiniteTargets
    (C := C) (P := P) (X := X) x]
  have hC'0 : conductance C' x ≠ 0 :=
    (inferInstance : IsRandomWalkWithWeights p' C').conductance_ne_zero x
  have hC'neTop : conductance C' x ≠ ∞ :=
    (IsRandomWalkWithWeights.conductance_lt_top
      (h := (inferInstance : IsRandomWalkWithWeights p' C')) x).ne
  calc
    conductance C' x *
        ⨅ A : {A : Set E // Aᶜ.Finite ∧ x ∉ A},
          escapeToSetProbability P' X' x A.1
        =
      ⨅ A : {A : Set E // Aᶜ.Finite ∧ x ∉ A},
        conductance C' x * escapeToSetProbability P' X' x A.1 := by
          rw [ENNReal.mul_iInf_of_ne hC'0 hC'neTop]
    _ ≤
        ⨅ A : {A : Set E // Aᶜ.Finite ∧ x ∉ A},
          conductance C x * escapeToSetProbability P X x A.1 := by
            refine iInf_mono ?_
            intro A
            exact
              cofiniteBoundaryConductance_mono_of_edgeWeights_le
                (p := p) (p' := p') (C := C) (C' := C')
                (P := P) (X := X) (P' := P') (X' := X')
                hCC' x A.2.1 A.2.2
    _ =
        conductance C x *
          ⨅ A : {A : Set E // Aᶜ.Finite ∧ x ∉ A},
            escapeToSetProbability P X x A.1 := by
              have hC0 : conductance C x ≠ 0 :=
                (inferInstance : IsRandomWalkWithWeights p C).conductance_ne_zero x
              have hCneTop : conductance C x ≠ ∞ :=
                (IsRandomWalkWithWeights.conductance_lt_top
                  (h := (inferInstance : IsRandomWalkWithWeights p C)) x).ne
              rw [ENNReal.mul_iInf_of_ne hC0 hCneTop]

/-- If `C' x y ≤ C x y` for every edge pair and the Markov chain with weights `C`
is recurrent, then the Markov chain with weights `C'` is also recurrent. -/
theorem randomWalkWithWeights_recurrent_of_edgeWeights_le
    {p p' : E → E → ℝ≥0∞} {C C' : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    {P' : E → ProbabilityMeasure Ω'} {X' : ℕ → Ω' → E}
    [IsRandomWalkWithWeights p C] [IsRandomWalkWithWeights p' C']
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p' ^ n) P' X']
    (hCC' : ∀ x y : E, C' x y ≤ C x y)
    (hrec : IsRecurrentMarkovChain P X) :
    IsRecurrentMarkovChain P' X' := by
  classical
  intro x
  -- Proof comment: convert recurrence at `x` into the vanishing of the effective conductance to
  -- infinity, then use the statewise monotonicity helper to pass the zero bound to `C'`.
  rw [isRecurrentState_iff_effectiveConductanceToInfinity_eq_zero
    (p := p') (C := C') (P := P') (X := X') (x₁ := x)]
  have hxrec :
      effectiveConductanceToInfinity C P X x = 0 := by
    exact
      (isRecurrentState_iff_effectiveConductanceToInfinity_eq_zero
        (p := p) (C := C) (P := P) (X := X) (x₁ := x)).mp (hrec x)
  refine le_antisymm ?_ bot_le
  calc
    effectiveConductanceToInfinity C' P' X' x
        ≤ effectiveConductanceToInfinity C P X x :=
          effectiveConductanceToInfinity_mono
            (p := p) (p' := p') (C := C) (C' := C')
            (P := P) (X := X) (P' := P') (X' := X') hCC' x
    _ = 0 := hxrec

/-- Splitting the ambient visible vertices by membership in `s`
separates the pullback-visible vertices from the extra ambient-visible vertices outside `s`. -/
private abbrev ambientVisibleEquivPullbackSum
    {s : Set E} (B : Set E) :
    {z : E // z ∉ B} ≃
      ({z : s // z ∉ (Subtype.val ⁻¹' B : Set s)} ⊕ {z : E // z ∉ B ∧ z ∉ s}) := by
  classical
  refine
    { toFun := fun y =>
        if hy : y.1 ∈ s then
          Sum.inl ⟨⟨y.1, hy⟩, by simpa using y.2⟩
        else
          Sum.inr ⟨y.1, y.2, hy⟩
      invFun := fun z =>
        match z with
        | Sum.inl y => ⟨y.1.1, by simpa using y.2⟩
        | Sum.inr y => ⟨y.1, y.2.1⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro y
    by_cases hy : y.1 ∈ s
    · simp [hy]
    · simp [hy]
  · intro z
    rcases z with y | y
    · have hy : y.1.1 ∈ s := y.1.2
      simp [hy]
    · simp [y.2.2]

omit [DiscreteMeasurableSpace E] in
/-- For the fixed ambient target `B`, the sink edge of the pulled-back
subgraph collapse is bounded directly by the ambient sink edge at `B`. -/
private theorem cofiniteTargetCollapse_sinkEdge_subgraph_le_ambient_of_pullbackTarget
    {G : SimpleGraph E} {s : Set E} [DiscreteMeasurableSpace ↑s] {G' : SimpleGraph s}
    {p : E → E → ℝ≥0∞} {p' : s → s → ℝ≥0∞}
    [IsSimpleRandomWalk p G] [IsSimpleRandomWalk p' G']
    (hsub : G' ≤ SimpleGraph.induce s G) (B : Set E)
    (y : {z : s // z ∉ (Subtype.val ⁻¹' B : Set s)}) :
    collapseConductance (simpleGraphWeights G') (Subtype.val ⁻¹' B : Set s)
        (Sum.inl y) (Sum.inr ()) ≤
      collapseConductance (simpleGraphWeights G) B
        (Sum.inl ⟨y.1.1, by simpa using y.2⟩) (Sum.inr ()) := by
  classical
  let A : Set s := Subtype.val ⁻¹' B
  have hmono :
      collapseConductance (simpleGraphWeights G') A (Sum.inl y) (Sum.inr ()) ≤
        collapseConductance (simpleGraphWeights (SimpleGraph.induce s G)) A
          (Sum.inl y) (Sum.inr ()) := by
    exact
      collapseConductance_mono A
        (simpleGraphWeights_le_of_isSubgraph (SimpleGraph.induce s G) G' hsub)
        (Sum.inl y) (Sum.inr ())
  let g : E → ℝ≥0∞ := fun z ↦ if z ∈ B then simpleGraphWeights G y.1 z else 0
  have hSubtypeSum :
      (∑' z : s, if z ∈ A then simpleGraphWeights G y.1 z.1 else 0) =
        ∑' z : s, g z := by
    -- Proof comment: on the subtype carrier, membership in the pullback target `A` is exactly
    -- ambient membership in `B`.
    refine tsum_congr fun z ↦ ?_
    simp [g, A]
  calc
    collapseConductance (simpleGraphWeights G') A (Sum.inl y) (Sum.inr ())
        ≤ collapseConductance (simpleGraphWeights (SimpleGraph.induce s G)) A
            (Sum.inl y) (Sum.inr ()) := hmono
    _ = ∑' z : s, if z ∈ A then simpleGraphWeights G y.1 z.1 else 0 := by
          -- Proof comment: the induced-graph sink edge is the pullback target sum over the
          -- subtype carrier.
          simp [A, collapseConductance_inl_inr, simpleGraphWeights_induce_apply]
    _ = ∑' z : s, g z := hSubtypeSum
    _ ≤ ∑' z : E, g z :=
          ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective g
    _ = collapseConductance (simpleGraphWeights G) B
          (Sum.inl ⟨y.1.1, by simpa [A] using y.2⟩) (Sum.inr ()) := by
            -- Proof comment: the ambient sink edge is the same fixed-target sum over `B`.
            simp [g, collapseConductance_inl_inr]

/-- For an ambient cofinite target `B`, the corresponding pulled-back
subgraph escape conductance is bounded by the ambient escape conductance at `B`. -/
private theorem cofiniteBoundaryConductance_subgraph_le_ambient_of_cofiniteTarget
    {G : SimpleGraph E} {s : Set E} [DiscreteMeasurableSpace ↑s] {G' : SimpleGraph s}
    {p : E → E → ℝ≥0∞} {p' : s → s → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    {P' : s → ProbabilityMeasure Ω'} {X' : ℕ → Ω' → s}
    [IsSimpleRandomWalk p G] [IsSimpleRandomWalk p' G']
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p' ^ n) P' X']
    (hsub : G' ≤ SimpleGraph.induce s G) (x : s)
    (B : {B : Set E // Bᶜ.Finite ∧ x.1 ∉ B}) :
    conductance (simpleGraphWeights G') x *
        escapeToSetProbability P' X' x (Subtype.val ⁻¹' B.1) ≤
      conductance (simpleGraphWeights G) x.1 *
        escapeToSetProbability P X x.1 B.1 := by
  classical
  let A : Set s := Subtype.val ⁻¹' B.1
  have hAfinite : (Aᶜ : Set s).Finite := by
    change ((Subtype.val ⁻¹' B.1 : Set s)ᶜ).Finite
    rw [← Set.preimage_compl]
    exact B.2.1.preimage_embedding
      (f := (show s ↪ E from ⟨Subtype.val, Subtype.val_injective⟩))
  have hxA : x ∉ A := by
    simpa [A] using B.2.2
  -- Local instance justification (proof-local temporary data): The finite network argument needs an enumeration available only from the finite complement witness.
  let : Fintype {z : s // z ∉ A} := hAfinite.fintype
  -- Local instance justification (proof-local temporary data): The finite network argument needs an enumeration available only from the finite complement witness.
  let : Fintype {z : E // z ∉ B.1} := B.2.1.fintype
  rw [escapeConductance_eq_collapsedEffectiveConductance
    (p := p') (C := simpleGraphWeights G') (P := P') (X := X') x hAfinite hxA]
  rw [escapeConductance_eq_collapsedEffectiveConductance
    (p := p) (C := simpleGraphWeights G) (P := P) (X := X) x.1 B.2.1 B.2.2]
  let xA : {z : s // z ∉ A} := ⟨x, hxA⟩
  let Extra := {z : E // z ∉ B.1 ∧ z ∉ s}
  have hExtraFinite : ({z : E | z ∉ B.1 ∧ z ∉ s} : Set E).Finite := by
    exact B.2.1.subset fun _ hz ↦ hz.1
  -- Local instance justification (proof-local temporary data): The finite network argument needs an enumeration available only from the finite complement witness.
  let : Fintype Extra := by
    dsimp [Extra]
    exact hExtraFinite.fintype
  let eVisible :
      {z : E // z ∉ B.1} ≃ ({z : s // z ∉ A} ⊕ Extra) := by
    dsimp [Extra]
    simpa [A] using ambientVisibleEquivPullbackSum (s := s) (B := B.1)
  let eB :
      ({z : E // z ∉ B.1} ⊕ Unit) ≃ (({z : s // z ∉ A} ⊕ Unit) ⊕ Extra) :=
    ((((Equiv.sumCongr eVisible (Equiv.refl Unit)).trans
        (Equiv.sumAssoc {z : s // z ∉ A} Extra Unit)).trans
      (Equiv.sumCongr (Equiv.refl {z : s // z ∉ A}) (Equiv.sumComm Extra Unit))).trans
      (Equiv.sumAssoc {z : s // z ∉ A} Unit Extra).symm)
  let Dsub :
      (({z : s // z ∉ A} ⊕ Unit) ⊕ Extra) →
        (({z : s // z ∉ A} ⊕ Unit) ⊕ Extra) → ℝ≥0∞ :=
    Sum.elim
      (fun u ↦ Sum.elim (collapseConductance (simpleGraphWeights G') A u) (fun _ ↦ 0))
      (fun _ _ ↦ 0)
  let Damb :
      (({z : s // z ∉ A} ⊕ Unit) ⊕ Extra) →
        (({z : s // z ∉ A} ⊕ Unit) ⊕ Extra) → ℝ≥0∞ :=
    fun u v ↦ collapseConductance (simpleGraphWeights G) B.1 (eB.symm u) (eB.symm v)
  let A0 : Set ((({z : s // z ∉ A} ⊕ Unit) ⊕ Extra)) := {Sum.inl (Sum.inl xA)}
  let A1 : Set ((({z : s // z ∉ A} ⊕ Unit) ⊕ Extra)) := {Sum.inl (Sum.inr ())}
  have heB_visible (y : {z : s // z ∉ A}) :
      eB.symm (Sum.inl (Sum.inl y)) = Sum.inl ⟨y.1.1, by simpa [A] using y.2⟩ := by
    -- Proof comment: the split-carrier equivalence sends the left visible summand back to the
    -- corresponding ambient visible vertex.
    simp [eB, eVisible, A]
  have heB_sink :
      eB.symm (Sum.inl (Sum.inr ())) = Sum.inr () := by
    -- Proof comment: the sink vertex is fixed by the carrier reindexing.
    simp [eB]
  have hDamb_symm : ∀ u v, Damb u v = Damb v u := by
    -- Proof comment: the ambient side is just the ambient collapsed network transported along
    -- `eB`, so symmetry is inherited from `collapseConductance`.
    intro u v
    simpa [Damb] using
      (collapseConductance_symmetric B.1
          (inferInstance : IsRandomWalkWithWeights p (simpleGraphWeights G)).symmetric (eB.symm u) (eB.symm v))
  have hDamb_finite : ∀ u, conductance Damb u < ∞ := by
    -- Proof comment: reindexing preserves the finite row conductances of the ambient collapsed
    -- network.
    intro u
    calc
      conductance Damb u
          = conductance (collapseConductance (simpleGraphWeights G) B.1) (eB.symm u) := by
              simpa [Damb] using
                (conductance_comp_equiv
                  (e := eB.symm) (D := collapseConductance (simpleGraphWeights G) B.1) u)
      _ < ∞ :=
        collapseConductance_conductance_lt_top B.2.1
          (inferInstance : IsRandomWalkWithWeights p (simpleGraphWeights G)).symmetric
          (inferInstance : IsRandomWalkWithWeights p (simpleGraphWeights G)).conductance_lt_top (eB.symm u)
  have hDsub_symm : ∀ u v, Dsub u v = Dsub v u := by
    -- Proof comment: on the left summand this is the subgraph collapsed symmetry; every edge
    -- touching the isolated right summand is `0`.
    intro u v
    rcases u with u | u <;> rcases v with v | v
    · simpa [Dsub] using
        (collapseConductance_symmetric A
          (inferInstance : IsRandomWalkWithWeights p' (simpleGraphWeights G')).symmetric u v)
    · simp [Dsub]
    · simp [Dsub]
    · simp [Dsub]
  have hDsub_finite : ∀ u, conductance Dsub u < ∞ := by
    -- Proof comment: left rows agree with the finite subgraph collapsed rows, while the isolated
    -- extra rows are identically `0`.
    intro u
    rcases u with u | u
    · simpa [conductance, Dsub, Fintype.sum_sum_type] using
        (collapseConductance_conductance_lt_top hAfinite
          (inferInstance : IsRandomWalkWithWeights p' (simpleGraphWeights G')).symmetric
          (inferInstance : IsRandomWalkWithWeights p' (simpleGraphWeights G')).conductance_lt_top u)
    · rw [conductance, tsum_fintype, Fintype.sum_sum_type]
      simp [Dsub]
  have hDmono : ∀ u v, Dsub u v ≤ Damb u v := by
    -- Proof comment: compare the visible-visible block by subgraph monotonicity, the visible-sink
    -- block by the direct sink-sum estimate at the fixed target `B`, reduce the sink-visible case
    -- by symmetry, and note that every edge touching the isolated right summand is `0` on `Dsub`.
    intro u v
    rcases u with u | u <;> rcases v with v | v
    · rcases u with y | u0 <;> rcases v with z | v0
      · simpa [Dsub, Damb, heB_visible y, heB_visible z, simpleGraphWeights_induce_apply] using!
          simpleGraphWeights_le_of_isSubgraph (SimpleGraph.induce s G) G' hsub y z
      · simpa [Dsub, Damb, heB_visible y, heB_sink, A] using
          cofiniteTargetCollapse_sinkEdge_subgraph_le_ambient_of_pullbackTarget
            (p := p) (p' := p') (hsub := hsub) (B := B.1) y
      · have hvisibleSink :
            Dsub (Sum.inl (Sum.inl z)) (Sum.inl (Sum.inr ())) ≤
              Damb (Sum.inl (Sum.inl z)) (Sum.inl (Sum.inr ())) := by
          simpa [Dsub, Damb, heB_visible z, heB_sink, A] using
            cofiniteTargetCollapse_sinkEdge_subgraph_le_ambient_of_pullbackTarget
              (p := p) (p' := p') (hsub := hsub) (B := B.1) z
        calc
          Dsub (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl z))
              = Dsub (Sum.inl (Sum.inl z)) (Sum.inl (Sum.inr ())) := by
                  simpa using
                    (hDsub_symm (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl z)))
          _ ≤ Damb (Sum.inl (Sum.inl z)) (Sum.inl (Sum.inr ())) := hvisibleSink
          _ = Damb (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl z)) := by
                symm
                simpa using
                  (hDamb_symm (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl z)))
      · simp [Dsub, Damb, heB_sink]
    · simp [Dsub, Damb]
    · simp [Dsub, Damb]
    · simp [Dsub, Damb]
  have hA0 : A0.Nonempty := ⟨Sum.inl (Sum.inl xA), by simp [A0]⟩
  have hA1 : A1.Nonempty := ⟨Sum.inl (Sum.inr ()), by simp [A1]⟩
  have hdisj : Disjoint A0 A1 := by
    rw [Set.disjoint_singleton_right]
    simp [A0]
  have hsubEq :
      _root_.ProbabilityTheory.Dirichlet.effectiveConductance Dsub A0 A1 =
        _root_.ProbabilityTheory.Dirichlet.effectiveConductance (collapseConductance (simpleGraphWeights G') A)
          ({Sum.inl xA} : Set ({z : s // z ∉ A} ⊕ Unit)) ({Sum.inr ()}) := by
    -- Proof comment: adjoining the isolated extra ambient-visible vertices does not change the
    -- subgraph effective conductance.
    have hA0Image :
        (Sum.inl '' ({Sum.inl xA} : Set ({z : s // z ∉ A} ⊕ Unit))) = A0 := by
      ext u
      simp [A0]
    have hA1Image :
        (Sum.inl '' ({Sum.inr ()} : Set ({z : s // z ∉ A} ⊕ Unit))) = A1 := by
      ext u
      simp [A1]
    rw [← hA0Image, ← hA1Image]
    exact Dirichlet.effectiveConductance_sumRightZero_eq
      (β := Extra) (collapseConductance (simpleGraphWeights G') A)
      ({Sum.inl xA} : Set ({z : s // z ∉ A} ⊕ Unit)) {Sum.inr ()}
  have hambEq :
      _root_.ProbabilityTheory.Dirichlet.effectiveConductance Damb A0 A1 =
        _root_.ProbabilityTheory.Dirichlet.effectiveConductance (collapseConductance (simpleGraphWeights G) B.1)
          ({Sum.inl ⟨x.1, B.2.2⟩} : Set ({z : E // z ∉ B.1} ⊕ Unit)) ({Sum.inr ()}) := by
    -- Proof comment: transporting the ambient collapse across `eB` identifies it with the
    -- ambient target `B` on the original ambient collapsed carrier.
    simpa [A0, A1, Damb, heB_visible xA, heB_sink] using
      (Dirichlet.effectiveConductance_comp_equiv
        (e := eB.symm) (D := collapseConductance (simpleGraphWeights G) B.1) A0 A1)
  have hRayleigh :
      _root_.ProbabilityTheory.Dirichlet.effectiveConductance Dsub A0 A1 ≤ _root_.ProbabilityTheory.Dirichlet.effectiveConductance Damb A0 A1 := by
    exact
      _root_.ProbabilityTheory.Dirichlet.effectiveConductance_mono hDamb_symm hDamb_finite hDsub_symm hDsub_finite
        hA0 hA1 hdisj hDmono
  exact ENNReal.ofReal_le_ofReal <| by
    calc
      _root_.ProbabilityTheory.Dirichlet.effectiveConductance (collapseConductance (simpleGraphWeights G') A)
          ({Sum.inl xA} : Set ({z : s // z ∉ A} ⊕ Unit)) ({Sum.inr ()})
          = _root_.ProbabilityTheory.Dirichlet.effectiveConductance Dsub A0 A1 := by
              symm
              exact hsubEq
      _ ≤ _root_.ProbabilityTheory.Dirichlet.effectiveConductance Damb A0 A1 := hRayleigh
      _ =
          _root_.ProbabilityTheory.Dirichlet.effectiveConductance (collapseConductance (simpleGraphWeights G) B.1)
            ({Sum.inl ⟨x.1, B.2.2⟩} : Set ({z : E // z ∉ B.1} ⊕ Unit)) ({Sum.inr ()}) := hambEq

/-- The subgraph walk has no larger effective conductance to infinity
than the ambient walk at the corresponding state. -/
theorem effectiveConductanceToInfinity_le_of_subgraph
    {G : SimpleGraph E} {s : Set E} [DiscreteMeasurableSpace ↑s] {G' : SimpleGraph s}
    {p : E → E → ℝ≥0∞} {p' : s → s → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    {P' : s → ProbabilityMeasure Ω'} {X' : ℕ → Ω' → s}
    [IsSimpleRandomWalk p G] [IsSimpleRandomWalk p' G']
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p' ^ n) P' X']
    (hsub : G' ≤ SimpleGraph.induce s G) (x : s) :
    effectiveConductanceToInfinity (simpleGraphWeights G') P' X' x ≤
      effectiveConductanceToInfinity (simpleGraphWeights G) P X x.1 := by
  classical
  rw [effectiveConductanceToInfinity_eq_iInf_cofiniteTargets
    (C := simpleGraphWeights G') (P := P') (X := X') x]
  rw [effectiveConductanceToInfinity_eq_iInf_cofiniteTargets
    (C := simpleGraphWeights G) (P := P) (X := X) x.1]
  have hC0 : conductance (simpleGraphWeights G') x ≠ 0 :=
    (inferInstance : IsRandomWalkWithWeights p' (simpleGraphWeights G')).conductance_ne_zero x
  have hCneTop : conductance (simpleGraphWeights G') x ≠ ∞ :=
      (IsRandomWalkWithWeights.conductance_lt_top
        (h := (inferInstance : IsSimpleRandomWalk p' G')) x).ne
  calc
    conductance (simpleGraphWeights G') x *
        ⨅ A' : {A' : Set s // A'ᶜ.Finite ∧ x ∉ A'},
          escapeToSetProbability P' X' x A'.1
        =
      ⨅ A' : {A' : Set s // A'ᶜ.Finite ∧ x ∉ A'},
        conductance (simpleGraphWeights G') x *
          escapeToSetProbability P' X' x A'.1 := by
            rw [ENNReal.mul_iInf_of_ne hC0 hCneTop]
    _ ≤
        ⨅ B : {B : Set E // Bᶜ.Finite ∧ x.1 ∉ B},
          conductance (simpleGraphWeights G) x.1 *
            escapeToSetProbability P X x.1 B.1 := by
              refine le_iInf fun B : {B : Set E // Bᶜ.Finite ∧ x.1 ∉ B} ↦ ?_
              let A : Set s := Subtype.val ⁻¹' B.1
              have hAfinite : (Aᶜ : Set s).Finite := by
                change ((Subtype.val ⁻¹' B.1 : Set s)ᶜ).Finite
                rw [← Set.preimage_compl]
                exact B.2.1.preimage_embedding
                  (f := (show s ↪ E from ⟨Subtype.val, Subtype.val_injective⟩))
              have hxA : x ∉ A := by
                simpa [A] using B.2.2
              calc
                ⨅ A' : {A' : Set s // A'ᶜ.Finite ∧ x ∉ A'},
                    conductance (simpleGraphWeights G') x *
                      escapeToSetProbability P' X' x A'.1
                    ≤ conductance (simpleGraphWeights G') x *
                        escapeToSetProbability P' X' x A := by
                          exact
                            iInf_le _ (show {A' : Set s // A'ᶜ.Finite ∧ x ∉ A'} from
                              ⟨A, ⟨hAfinite, hxA⟩⟩)
                _ ≤ conductance (simpleGraphWeights G) x.1 *
                      escapeToSetProbability P X x.1 B.1 := by
                        simpa [A] using
                          cofiniteBoundaryConductance_subgraph_le_ambient_of_cofiniteTarget
                            (p := p) (p' := p') (P := P) (X := X) (P' := P') (X' := X')
                            hsub x B
    _ =
        conductance (simpleGraphWeights G) x.1 *
          ⨅ B : {B : Set E // Bᶜ.Finite ∧ x.1 ∉ B},
            escapeToSetProbability P X x.1 B.1 := by
              have hC0' : conductance (simpleGraphWeights G) x.1 ≠ 0 :=
                (inferInstance : IsRandomWalkWithWeights p (simpleGraphWeights G)).conductance_ne_zero x.1
              have hCneTop' : conductance (simpleGraphWeights G) x.1 ≠ ∞ :=
                (IsRandomWalkWithWeights.conductance_lt_top
                  (h := (inferInstance : IsSimpleRandomWalk p G)) x.1).ne
              rw [ENNReal.mul_iInf_of_ne hC0' hCneTop']

/-- Passing from a recurrent simple random walk on `G` to a simple random walk on a subgraph of an
induced graph preserves recurrence. -/
theorem simpleRandomWalk_recurrent_of_subgraph
    {G : SimpleGraph E} {s : Set E} [DiscreteMeasurableSpace ↑s] {G' : SimpleGraph s}
    {p : E → E → ℝ≥0∞} {p' : s → s → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    {P' : s → ProbabilityMeasure Ω'} {X' : ℕ → Ω' → s}
    [IsSimpleRandomWalk p G] [IsSimpleRandomWalk p' G']
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p' ^ n) P' X']
    (hsub : G' ≤ SimpleGraph.induce s G)
    (hrec : IsRecurrentMarkovChain P X) :
    IsRecurrentMarkovChain P' X' := by
  classical
  intro x
  rw [isRecurrentState_iff_effectiveConductanceToInfinity_eq_zero
    (p := p') (C := simpleGraphWeights G') (P := P') (X := X') (x₁ := x)]
  have hxrec :
      effectiveConductanceToInfinity (simpleGraphWeights G) P X x.1 = 0 := by
    exact
      (isRecurrentState_iff_effectiveConductanceToInfinity_eq_zero
        (p := p) (C := simpleGraphWeights G) (P := P) (X := X) (x₁ := x.1)).mp
        (hrec x.1)
  refine le_antisymm ?_ bot_le
  calc
    effectiveConductanceToInfinity (simpleGraphWeights G') P' X' x
        ≤ effectiveConductanceToInfinity (simpleGraphWeights G) P X x.1 :=
          effectiveConductanceToInfinity_le_of_subgraph
            (p := p) (p' := p') (P := P) (X := X) (P' := P') (X' := X')
            hsub x
    _ = 0 := hxrec

end ProbabilityTheory
