/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Ziyu Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Metric completion by Cauchy sequences

A formal limit is a Cauchy sequence. Two formal limits are equivalent when the
distances between corresponding terms tend to zero. The limit of those distances
defines a metric on the quotient. The quotient is complete and equivalent as a type
to the uniform completion. Constant sequences give an isometric embedding with dense
range and represent the limits of convergent sequences in the original space.

## References

* Terence Tao, *Analysis II*, Chapter 1, Section 1.4.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

open Filter

universe u

/-- A formal limit is a natural-number-indexed Cauchy sequence in a metric space. -/
def FormalLimit (X : Type u) [MetricSpace X] : Type u :=
  { x : ℕ → X // CauchySeq x }

/-- The relation identifying two formal limits when their pointwise distance tends to `0`. -/
def FormalLimitRel (X : Type u) [MetricSpace X] (x y : FormalLimit X) : Prop :=
  Tendsto (fun n => Dist.dist (x.1 n) (y.1 n)) atTop (nhds 0)

/-- Reflexivity of the formal-limit relation. -/
lemma FormalLimitRel.refl (X : Type u) [MetricSpace X] (x : FormalLimit X) :
    FormalLimitRel (X := X) x x := by
  simpa [FormalLimitRel] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))

/-- Symmetry of the formal-limit relation. -/
lemma FormalLimitRel.symm (X : Type u) [MetricSpace X] (x y : FormalLimit X) :
    FormalLimitRel (X := X) x y → FormalLimitRel (X := X) y x := by
  intro hxy
  simpa [FormalLimitRel, _root_.dist_comm] using hxy

/-- Transitivity of the formal-limit relation. -/
lemma FormalLimitRel.trans (X : Type u) [MetricSpace X]
    (x y z : FormalLimit X) :
    FormalLimitRel (X := X) x y → FormalLimitRel (X := X) y z →
      FormalLimitRel (X := X) x z := by
  intro hxy hyz
  have hnonneg : ∀ n, 0 ≤ Dist.dist (x.1 n) (z.1 n) := by
    intro n
    exact dist_nonneg
  have hle :
      ∀ n, Dist.dist (x.1 n) (z.1 n) ≤ Dist.dist (x.1 n) (y.1 n) + Dist.dist (y.1 n) (z.1 n) := by
    intro n
    exact _root_.dist_triangle (x.1 n) (y.1 n) (z.1 n)
  have hsum :
      Tendsto (fun n => Dist.dist (x.1 n) (y.1 n) + Dist.dist (y.1 n) (z.1 n)) atTop (nhds 0) := by
    simpa using hxy.add hyz
  exact squeeze_zero hnonneg hle hsum

/-- Convergence of pointwise distances to zero is an equivalence relation on Cauchy sequences. -/
lemma formalLimitRel_equivalence (X : Type u) [MetricSpace X] :
    Equivalence (FormalLimitRel (X := X)) := by
  constructor
  · intro x
    exact FormalLimitRel.refl (X := X) x
  · intro x y hxy
    exact FormalLimitRel.symm (X := X) x y hxy
  · intro x y z hxy hyz
    exact FormalLimitRel.trans (X := X) x y z hxy hyz

/-- The setoid induced by the formal-limit relation. -/
def FormalLimitSetoid (X : Type u) [MetricSpace X] : Setoid (FormalLimit X) :=
  { r := FormalLimitRel (X := X), iseqv := formalLimitRel_equivalence (X := X) }

/-- The completion via formal limits as a quotient of formal symbols. -/
def CompletionViaFormalLimits (X : Type u) [MetricSpace X] : Type u :=
  Quotient (FormalLimitSetoid (X := X))

/-- The pointwise distance between two Cauchy representatives is
itself a Cauchy sequence. -/
lemma FormalLimit.cauchySeq_dist (X : Type u) [MetricSpace X] (x y : FormalLimit X) :
    CauchySeq (fun n : ℕ => Dist.dist (x.1 n) (y.1 n)) := by
  rcases (Metric.cauchySeq_iff).1 x.2 with hx
  rcases (Metric.cauchySeq_iff).1 y.2 with hy
  refine (Metric.cauchySeq_iff).2 ?_
  intro ε hε
  have hε' : 0 < ε / 2 := by
    linarith
  rcases hx (ε / 2) hε' with ⟨Nx, hNx⟩
  rcases hy (ε / 2) hε' with ⟨Ny, hNy⟩
  refine ⟨max Nx Ny, ?_⟩
  intro m hm n hn
  have hmx : Nx ≤ m := le_trans (le_max_left _ _) hm
  have hmy : Ny ≤ m := le_trans (le_max_right _ _) hm
  have hnx : Nx ≤ n := le_trans (le_max_left _ _) hn
  have hny : Ny ≤ n := le_trans (le_max_right _ _) hn
  have hxmn : Dist.dist (x.1 m) (x.1 n) < ε / 2 := hNx m hmx n hnx
  have hymn : Dist.dist (y.1 m) (y.1 n) < ε / 2 := hNy m hmy n hny
  have hle :
      Dist.dist (Dist.dist (x.1 m) (y.1 m)) (Dist.dist (x.1 n) (y.1 n)) ≤
        Dist.dist (x.1 m) (x.1 n) + Dist.dist (y.1 m) (y.1 n) := by
    exact dist_dist_dist_le (x.1 m) (y.1 m) (x.1 n) (y.1 n)
  have hsum : Dist.dist (x.1 m) (x.1 n) + Dist.dist (y.1 m) (y.1 n) < ε := by
    linarith
  exact lt_of_le_of_lt hle hsum

/-- The distance between Cauchy representatives is the limit of their pointwise distances. -/
noncomputable def FormalLimit.dist (X : Type u) [MetricSpace X]
    (x y : FormalLimit X) : ℝ :=
  limUnder atTop (fun n : ℕ => Dist.dist (x.1 n) (y.1 n))

/-- The representative-level distance is the limit of pointwise
distances. -/
lemma FormalLimit.tendsto_dist (X : Type u) [MetricSpace X]
    (x y : FormalLimit X) :
    Tendsto (fun n : ℕ => Dist.dist (x.1 n) (y.1 n)) atTop
      (nhds (FormalLimit.dist (X := X) x y)) := by
  have hcy : CauchySeq (fun n : ℕ => Dist.dist (x.1 n) (y.1 n)) :=
    FormalLimit.cauchySeq_dist (X := X) x y
  simpa [FormalLimit.dist] using (CauchySeq.tendsto_limUnder hcy)

/-- The representative-level distance respects the formal-limit
equivalence relation. -/
lemma FormalLimit.dist_congr (X : Type u) [MetricSpace X]
    (x y x' y' : FormalLimit X) :
    FormalLimitRel (X := X) x x' → FormalLimitRel (X := X) y y' →
      FormalLimit.dist (X := X) x y =
        FormalLimit.dist (X := X) x' y' := by
  intro hxx' hyy'
  have hnonneg :
      ∀ n, 0 ≤ Dist.dist (Dist.dist (x.1 n) (y.1 n)) (Dist.dist (x'.1 n) (y'.1 n)) := by
    intro n
    exact dist_nonneg
  have hle :
      ∀ n,
        Dist.dist (Dist.dist (x.1 n) (y.1 n)) (Dist.dist (x'.1 n) (y'.1 n)) ≤
          Dist.dist (x.1 n) (x'.1 n) + Dist.dist (y.1 n) (y'.1 n) := by
    intro n
    exact dist_dist_dist_le (x.1 n) (y.1 n) (x'.1 n) (y'.1 n)
  have hsum :
      Tendsto (fun n => Dist.dist (x.1 n) (x'.1 n) + Dist.dist (y.1 n) (y'.1 n)) atTop (nhds 0) := by
    simpa using hxx'.add hyy'
  have hdist :
      Tendsto
        (fun n =>
          Dist.dist (Dist.dist (x.1 n) (y.1 n)) (Dist.dist (x'.1 n) (y'.1 n))) atTop (nhds 0) := by
    exact squeeze_zero hnonneg hle hsum
  have hxy :
      Tendsto (fun n : ℕ => Dist.dist (x.1 n) (y.1 n)) atTop
        (nhds (FormalLimit.dist (X := X) x y)) := by
    exact FormalLimit.tendsto_dist (X := X) x y
  have hx'y' :
      Tendsto (fun n : ℕ => Dist.dist (x'.1 n) (y'.1 n)) atTop
        (nhds (FormalLimit.dist (X := X) x' y')) := by
    exact FormalLimit.tendsto_dist (X := X) x' y'
  have hdist' :
      Tendsto
        (fun n =>
          Dist.dist (Dist.dist (x'.1 n) (y'.1 n)) (Dist.dist (x.1 n) (y.1 n))) atTop (nhds 0) := by
    simpa [_root_.dist_comm] using hdist
  have hxy_to :
      Tendsto (fun n : ℕ => Dist.dist (x.1 n) (y.1 n)) atTop
        (nhds (FormalLimit.dist (X := X) x' y')) := by
    exact tendsto_of_tendsto_of_dist hx'y' hdist'
  exact tendsto_nhds_unique hxy hxy_to

/-- The distance on the formal completion, defined by limits of distances. -/
noncomputable def completionViaFormalLimitsDist (X : Type u) [MetricSpace X] :
    CompletionViaFormalLimits X → CompletionViaFormalLimits X → ℝ :=
  fun qx qy =>
    Quotient.liftOn₂ qx qy
      (fun x y => FormalLimit.dist (X := X) x y)
      (FormalLimit.dist_congr (X := X))

/-- A formal limit maps to the limit of its embedded sequence in the uniform completion. -/
noncomputable def FormalLimit.toCompletion (X : Type u)
    [MetricSpace X] (x : FormalLimit X) : UniformSpace.Completion X :=
  let hCauchy :
      CauchySeq (fun n => (x.1 n : UniformSpace.Completion X)) :=
    (UniformContinuous.comp_cauchySeq (UniformSpace.Completion.uniformContinuous_coe (α := X)) x.2)
  @limUnder _ _ _ hCauchy.1.nonempty atTop (fun n => (x.1 n : UniformSpace.Completion X))

/-- The coerced sequence converges to its chosen completion point. -/
lemma FormalLimit.tendsto_coe_toCompletion (X : Type u)
    [MetricSpace X] (x : FormalLimit X) :
    Tendsto (fun n => (x.1 n : UniformSpace.Completion X)) atTop
      (nhds (FormalLimit.toCompletion (X := X) x)) := by
  let hCauchy :
      CauchySeq (fun n => (x.1 n : UniformSpace.Completion X)) :=
    (UniformContinuous.comp_cauchySeq (UniformSpace.Completion.uniformContinuous_coe (α := X)) x.2)
  have hlim :
      Tendsto (fun n => (x.1 n : UniformSpace.Completion X)) atTop
        (nhds (@limUnder _ _ _ hCauchy.1.nonempty atTop
          (fun n => (x.1 n : UniformSpace.Completion X)))) :=
    CauchySeq.tendsto_limUnder hCauchy
  simpa [FormalLimit.toCompletion] using hlim

/-- Equivalent formal limits map to the same completion point. -/
lemma FormalLimit.toCompletion_congr (X : Type u)
    [MetricSpace X] (x y : FormalLimit X) :
    FormalLimitRel (X := X) x y →
      FormalLimit.toCompletion (X := X) x =
        FormalLimit.toCompletion (X := X) y := by
  intro hxy
  have hx :
      Tendsto (fun n => (x.1 n : UniformSpace.Completion X)) atTop
        (nhds (FormalLimit.toCompletion (X := X) x)) :=
    FormalLimit.tendsto_coe_toCompletion (X := X) x
  have hy :
      Tendsto (fun n => (y.1 n : UniformSpace.Completion X)) atTop
        (nhds (FormalLimit.toCompletion (X := X) y)) :=
    FormalLimit.tendsto_coe_toCompletion (X := X) y
  have hdist :
      Tendsto
        (fun n => Dist.dist ((x.1 n : UniformSpace.Completion X)) (y.1 n)) atTop (nhds 0) := by
    simpa [FormalLimitRel, UniformSpace.Completion.dist_eq] using hxy
  have hy_to :
      Tendsto (fun n => (y.1 n : UniformSpace.Completion X)) atTop
        (nhds (FormalLimit.toCompletion (X := X) x)) :=
    tendsto_of_tendsto_of_dist hx hdist
  exact tendsto_nhds_unique hy_to hy

/-- The map from the formal completion to the uniform completion. -/
noncomputable def CompletionViaFormalLimits.toCompletion (X : Type u)
    [MetricSpace X] :
    CompletionViaFormalLimits X → UniformSpace.Completion X :=
  Quotient.lift (FormalLimit.toCompletion (X := X))
    (FormalLimit.toCompletion_congr (X := X))

/-- Powers of `1/2` are eventually below any positive threshold. -/
private lemma pow_half_eventually_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, (1 / 2 : ℝ) ^ n < ε := by
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds (0 : ℝ)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one)
  rcases (Metric.tendsto_atTop.1 hpow) ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  have hdist : Dist.dist ((1 / 2 : ℝ) ^ n) 0 < ε := hN n hn
  have hdist' : |(1 / 2 : ℝ) ^ n - 0| < ε := by
    simpa [Real.dist_eq] using hdist
  have habs : |(1 / 2 : ℝ) ^ n| < ε := by
    simpa using hdist'
  exact (abs_lt.1 habs).2

/-- The map to the uniform completion is surjective. -/
lemma CompletionViaFormalLimits.toCompletion_surjective (X : Type u)
    [MetricSpace X] :
    Function.Surjective (CompletionViaFormalLimits.toCompletion (X := X)) := by
  classical
  intro z
  have hDense : DenseRange ((↑) : X → UniformSpace.Completion X) :=
    UniformSpace.Completion.denseRange_coe
  have hDense' :
      ∀ z : UniformSpace.Completion X, ∀ r > 0, ∃ y : X,
        Dist.dist z (y : UniformSpace.Completion X) < r :=
    (Metric.denseRange_iff).1 hDense
  let a : ℕ → X := fun n =>
    Classical.choose
      (hDense' z ((1 / 2 : ℝ) ^ n) (pow_pos one_half_pos n))
  have ha : ∀ n, Dist.dist z (a n : UniformSpace.Completion X) < (1 / 2 : ℝ) ^ n := by
    intro n
    exact Classical.choose_spec
      (hDense' z ((1 / 2 : ℝ) ^ n) (pow_pos one_half_pos n))
  have ha_cauchy : CauchySeq a := by
    refine (Metric.cauchySeq_iff).2 ?_
    intro ε hε
    have hε2 : 0 < ε / 2 := by
      linarith
    rcases pow_half_eventually_lt (ε / 2) hε2 with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro m hm n hn
    have hm' : Dist.dist z (a m : UniformSpace.Completion X) < ε / 2 := by
      exact lt_trans (ha m) (hN m hm)
    have hn' : Dist.dist z (a n : UniformSpace.Completion X) < ε / 2 := by
      exact lt_trans (ha n) (hN n hn)
    have hle :
        Dist.dist (a m : UniformSpace.Completion X) (a n : UniformSpace.Completion X) ≤
          Dist.dist (a m : UniformSpace.Completion X) z + Dist.dist z (a n : UniformSpace.Completion X) := by
      exact _root_.dist_triangle (a m : UniformSpace.Completion X) z (a n : UniformSpace.Completion X)
    have hm'' : Dist.dist (a m : UniformSpace.Completion X) z < ε / 2 := by
      simpa [_root_.dist_comm] using hm'
    have hsum' :
        Dist.dist (a m : UniformSpace.Completion X) z + Dist.dist z (a n : UniformSpace.Completion X) <
          ε / 2 + ε / 2 := add_lt_add hm'' hn'
    have hsum :
        Dist.dist (a m : UniformSpace.Completion X) z + Dist.dist z (a n : UniformSpace.Completion X) < ε := by
      simpa [add_halves] using hsum'
    have hlt :
        Dist.dist (a m : UniformSpace.Completion X) (a n : UniformSpace.Completion X) < ε :=
      lt_of_le_of_lt hle hsum
    simpa [UniformSpace.Completion.dist_eq] using hlt
  let x : FormalLimit X := ⟨a, ha_cauchy⟩
  refine ⟨Quotient.mk (FormalLimitSetoid (X := X)) x, ?_⟩
  have hdist :
      Tendsto (fun n => Dist.dist (a n : UniformSpace.Completion X) z) atTop (nhds 0) := by
    have hnonneg : ∀ n, 0 ≤ Dist.dist (a n : UniformSpace.Completion X) z := by
      intro n
      exact dist_nonneg
    have hle : ∀ n, Dist.dist (a n : UniformSpace.Completion X) z ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      exact le_of_lt (by simpa [_root_.dist_comm] using ha n)
    have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds (0 : ℝ)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one)
    exact squeeze_zero hnonneg hle hpow
  have hlimz :
      Tendsto (fun n => (a n : UniformSpace.Completion X)) atTop (nhds z) :=
    (tendsto_iff_dist_tendsto_zero).2 hdist
  have hlimUnder :
      Tendsto (fun n => (a n : UniformSpace.Completion X)) atTop
        (nhds (FormalLimit.toCompletion (X := X) x)) :=
    FormalLimit.tendsto_coe_toCompletion (X := X) x
  have hEq :
      FormalLimit.toCompletion (X := X) x = z :=
    tendsto_nhds_unique hlimUnder hlimz
  simpa [CompletionViaFormalLimits.toCompletion, hEq]

/-- The map to the uniform completion is injective. -/
lemma CompletionViaFormalLimits.toCompletion_injective (X : Type u)
    [MetricSpace X] :
    Function.Injective (CompletionViaFormalLimits.toCompletion (X := X)) := by
  intro qx qy hxy
  refine Quotient.inductionOn₂ qx qy ?_ hxy
  intro x y hxy
  have hxy' :
      FormalLimit.toCompletion (X := X) x =
        FormalLimit.toCompletion (X := X) y := by
    simpa [CompletionViaFormalLimits.toCompletion] using hxy
  have hx :
      Tendsto (fun n => (x.1 n : UniformSpace.Completion X)) atTop
        (nhds (FormalLimit.toCompletion (X := X) x)) :=
    FormalLimit.tendsto_coe_toCompletion (X := X) x
  have hy0 :
      Tendsto (fun n => (y.1 n : UniformSpace.Completion X)) atTop
        (nhds (FormalLimit.toCompletion (X := X) y)) :=
    FormalLimit.tendsto_coe_toCompletion (X := X) y
  have hy :
      Tendsto (fun n => (y.1 n : UniformSpace.Completion X)) atTop
        (nhds (FormalLimit.toCompletion (X := X) x)) := by
    simpa [hxy'.symm] using hy0
  have hx0 :
      Tendsto
        (fun n =>
          Dist.dist ((x.1 n : UniformSpace.Completion X))
            (FormalLimit.toCompletion (X := X) x))
        atTop (nhds 0) :=
    (tendsto_iff_dist_tendsto_zero).1 hx
  have hy0' :
      Tendsto
        (fun n =>
          Dist.dist ((y.1 n : UniformSpace.Completion X))
            (FormalLimit.toCompletion (X := X) x))
        atTop (nhds 0) :=
    (tendsto_iff_dist_tendsto_zero).1 hy
  have hsum :
      Tendsto
        (fun n =>
          Dist.dist ((x.1 n : UniformSpace.Completion X))
              (FormalLimit.toCompletion (X := X) x) +
            Dist.dist ((y.1 n : UniformSpace.Completion X))
              (FormalLimit.toCompletion (X := X) x))
        atTop (nhds 0) := by
    simpa using hx0.add hy0'
  have hnonneg :
      ∀ n, 0 ≤ Dist.dist ((x.1 n : UniformSpace.Completion X)) (y.1 n) := by
    intro n
    exact dist_nonneg
  have hle :
      ∀ n,
        Dist.dist ((x.1 n : UniformSpace.Completion X)) (y.1 n) ≤
          Dist.dist ((x.1 n : UniformSpace.Completion X))
              (FormalLimit.toCompletion (X := X) x) +
            Dist.dist ((y.1 n : UniformSpace.Completion X))
              (FormalLimit.toCompletion (X := X) x) := by
    intro n
    have hle' :
        Dist.dist ((x.1 n : UniformSpace.Completion X)) (y.1 n) ≤
          Dist.dist ((x.1 n : UniformSpace.Completion X))
              (FormalLimit.toCompletion (X := X) x) +
            Dist.dist (FormalLimit.toCompletion (X := X) x)
              (y.1 n : UniformSpace.Completion X) := by
      exact _root_.dist_triangle (x.1 n : UniformSpace.Completion X)
        (FormalLimit.toCompletion (X := X) x)
        (y.1 n : UniformSpace.Completion X)
    simpa [_root_.dist_comm] using hle'
  have hdist :
      Tendsto
        (fun n => Dist.dist ((x.1 n : UniformSpace.Completion X)) (y.1 n)) atTop (nhds 0) :=
    squeeze_zero hnonneg hle hsum
  have hdist' :
      Tendsto (fun n => Dist.dist (x.1 n) (y.1 n)) atTop (nhds 0) := by
    simpa [UniformSpace.Completion.dist_eq] using hdist
  have hrel : FormalLimitRel (X := X) x y := hdist'
  exact Quotient.sound hrel

/-- The comparison map identifies the Cauchy-sequence quotient with the uniform completion. -/
noncomputable def CompletionViaFormalLimits.equivCompletion (X : Type u) [MetricSpace X] :
    CompletionViaFormalLimits X ≃ UniformSpace.Completion X :=
  Equiv.ofBijective (CompletionViaFormalLimits.toCompletion (X := X))
    ⟨CompletionViaFormalLimits.toCompletion_injective (X := X),
      CompletionViaFormalLimits.toCompletion_surjective (X := X)⟩

/-- The comparison equivalence acts by the descended comparison map. -/
lemma CompletionViaFormalLimits.equivCompletion_apply (X : Type u) [MetricSpace X]
    (q : CompletionViaFormalLimits X) :
    CompletionViaFormalLimits.equivCompletion X q =
      CompletionViaFormalLimits.toCompletion X q := rfl

/-- The formal-limit completion is (noncanonically) equivalent to the
uniform completion. -/
theorem completionViaFormalLimits_equiv_uniformCompletion (X : Type u) [MetricSpace X] :
    Nonempty (CompletionViaFormalLimits X ≃ UniformSpace.Completion X) := by
  exact ⟨CompletionViaFormalLimits.equivCompletion X⟩

/-- `dist` vanishes on identical classes. -/
lemma CompletionViaFormalLimits.dist_self (X : Type u) [MetricSpace X] :
    ∀ q : CompletionViaFormalLimits X, completionViaFormalLimitsDist X q q = 0 := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  have hlim :
      FormalLimit.dist (X := X) x x = (0 : ℝ) := by
    have h1 :
        Tendsto (fun n : ℕ => Dist.dist (x.1 n) (x.1 n)) atTop
          (nhds (FormalLimit.dist (X := X) x x)) := by
      exact FormalLimit.tendsto_dist (X := X) x x
    have h0 :
        Tendsto (fun n : ℕ => Dist.dist (x.1 n) (x.1 n)) atTop (nhds (0 : ℝ)) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
    exact tendsto_nhds_unique h1 h0
  simpa [completionViaFormalLimitsDist, hlim]

/-- The formal-limit distance is symmetric. -/
lemma CompletionViaFormalLimits.dist_comm (X : Type u) [MetricSpace X] :
    ∀ qx qy : CompletionViaFormalLimits X,
      completionViaFormalLimitsDist X qx qy = completionViaFormalLimitsDist X qy qx := by
  intro qx qy
  refine Quotient.inductionOn₂ qx qy ?_
  intro x y
  have h1 :
      Tendsto (fun n : ℕ => Dist.dist (x.1 n) (y.1 n)) atTop
        (nhds (FormalLimit.dist (X := X) x y)) := by
    exact FormalLimit.tendsto_dist (X := X) x y
  have h2 :
      Tendsto (fun n : ℕ => Dist.dist (y.1 n) (x.1 n)) atTop
        (nhds (FormalLimit.dist (X := X) y x)) := by
    exact FormalLimit.tendsto_dist (X := X) y x
  have hcomm :
      FormalLimit.dist (X := X) x y =
        FormalLimit.dist (X := X) y x := by
    apply tendsto_nhds_unique h1
    simpa [_root_.dist_comm] using h2
  simpa [completionViaFormalLimitsDist, hcomm]

/-- The formal-limit distance satisfies the triangle inequality. -/
lemma CompletionViaFormalLimits.dist_triangle (X : Type u) [MetricSpace X] :
    ∀ qx qy qz : CompletionViaFormalLimits X,
      completionViaFormalLimitsDist X qx qz ≤
        completionViaFormalLimitsDist X qx qy + completionViaFormalLimitsDist X qy qz := by
  intro qx qy qz
  refine Quotient.inductionOn₃ qx qy qz ?_
  intro x y z
  have hleft :
      Tendsto (fun n : ℕ => Dist.dist (x.1 n) (z.1 n)) atTop
        (nhds (FormalLimit.dist (X := X) x z)) := by
    exact FormalLimit.tendsto_dist (X := X) x z
  have hright :
      Tendsto (fun n : ℕ => Dist.dist (x.1 n) (y.1 n) + Dist.dist (y.1 n) (z.1 n)) atTop
        (nhds
          (FormalLimit.dist (X := X) x y +
            FormalLimit.dist (X := X) y z)) := by
    exact (FormalLimit.tendsto_dist (X := X) x y).add
      (FormalLimit.tendsto_dist (X := X) y z)
  have hle :
      Filter.Eventually
        (fun n =>
          Dist.dist (x.1 n) (z.1 n) ≤ Dist.dist (x.1 n) (y.1 n) + Dist.dist (y.1 n) (z.1 n))
        atTop := by
    exact Filter.Eventually.of_forall (fun n =>
      _root_.dist_triangle (x.1 n) (y.1 n) (z.1 n))
  have hlim :
      FormalLimit.dist (X := X) x z ≤
        FormalLimit.dist (X := X) x y +
          FormalLimit.dist (X := X) y z :=
    tendsto_le_of_eventuallyLE hleft hright hle
  simpa [completionViaFormalLimitsDist] using hlim

/-- Distance zero gives equality in the quotient. -/
lemma CompletionViaFormalLimits.eq_of_dist_eq_zero (X : Type u) [MetricSpace X] :
    ∀ {qx qy : CompletionViaFormalLimits X},
      completionViaFormalLimitsDist X qx qy = 0 → qx = qy := by
  intro qx qy
  refine Quotient.inductionOn₂ qx qy ?_
  intro x y hxy
  have hxy' :
      FormalLimit.dist (X := X) x y = (0 : ℝ) := by
    simpa [completionViaFormalLimitsDist] using hxy
  have hrel : FormalLimitRel (X := X) x y := by
    have hlim :
        Tendsto (fun n : ℕ => Dist.dist (x.1 n) (y.1 n)) atTop
          (nhds (FormalLimit.dist (X := X) x y)) := by
      exact FormalLimit.tendsto_dist (X := X) x y
    simpa [FormalLimitRel, hxy'] using hlim
  exact Quotient.sound hrel

/-- The pseudo-metric structure on the formal completion. -/
noncomputable def CompletionViaFormalLimits.pseudoMetricSpace (X : Type u)
    [MetricSpace X] : PseudoMetricSpace (CompletionViaFormalLimits X) :=
  { dist := completionViaFormalLimitsDist X
    dist_self := CompletionViaFormalLimits.dist_self (X := X)
    dist_comm := CompletionViaFormalLimits.dist_comm (X := X)
    dist_triangle := CompletionViaFormalLimits.dist_triangle (X := X)
    edist := fun x y => ENNReal.ofReal (completionViaFormalLimitsDist X x y)
    edist_dist := fun _ _ => rfl
    toUniformSpace :=
      UniformSpace.ofDist (completionViaFormalLimitsDist X)
        (CompletionViaFormalLimits.dist_self (X := X))
        (CompletionViaFormalLimits.dist_comm (X := X))
        (CompletionViaFormalLimits.dist_triangle (X := X))
    toBornology :=
      Bornology.ofDist (completionViaFormalLimitsDist X)
        (CompletionViaFormalLimits.dist_comm (X := X))
        (CompletionViaFormalLimits.dist_triangle (X := X)) }

/-- The formal-limit completion carries a metric-space structure. -/
noncomputable def CompletionViaFormalLimits.metricSpace (X : Type u) [MetricSpace X] :
    MetricSpace (CompletionViaFormalLimits X) :=
  MetricSpace.mk
    (toPseudoMetricSpace := CompletionViaFormalLimits.pseudoMetricSpace (X := X))
    (CompletionViaFormalLimits.eq_of_dist_eq_zero (X := X))

/-- The limit of pointwise distances is independent of representatives and defines a metric on the quotient of Cauchy sequences. -/
theorem completionViaFormalLimitsDist_wellDefined_and_metricSpace (X : Type u) [MetricSpace X] :
    (∀ x y x' y' : FormalLimit X,
      FormalLimitRel (X := X) x x' → FormalLimitRel (X := X) y y' →
        completionViaFormalLimitsDist X
            (Quotient.mk (FormalLimitSetoid (X := X)) x)
            (Quotient.mk (FormalLimitSetoid (X := X)) y) =
          completionViaFormalLimitsDist X
            (Quotient.mk (FormalLimitSetoid (X := X)) x')
            (Quotient.mk (FormalLimitSetoid (X := X)) y')) ∧
    Nonempty (MetricSpace (CompletionViaFormalLimits X)) := by
  refine And.intro ?_ ?_
  · intro x y x' y' hxx' hyy'
    simpa [completionViaFormalLimitsDist] using
      (FormalLimit.dist_congr (X := X) x y x' y' hxx' hyy')
  · exact ⟨CompletionViaFormalLimits.metricSpace (X := X)⟩

/-- The formal-limit distance does not depend on the chosen Cauchy
representatives. -/
lemma completionViaFormalLimitsDist_wellDefined (X : Type u) [MetricSpace X] :
    ∀ x y x' y' : FormalLimit X,
      FormalLimitRel (X := X) x x' → FormalLimitRel (X := X) y y' →
        completionViaFormalLimitsDist X
            (Quotient.mk (FormalLimitSetoid (X := X)) x)
            (Quotient.mk (FormalLimitSetoid (X := X)) y) =
          completionViaFormalLimitsDist X
            (Quotient.mk (FormalLimitSetoid (X := X)) x')
            (Quotient.mk (FormalLimitSetoid (X := X)) y') := by
  intro x y x' y' hxx' hyy'
  simpa [completionViaFormalLimitsDist] using
    (FormalLimit.dist_congr (X := X) x y x' y' hxx' hyy')

/-- The quotient of Cauchy sequences carries the metric defined by limits of pointwise distances. -/
noncomputable instance completionViaFormalLimitsMetricSpace (X : Type u) [MetricSpace X] :
    MetricSpace (CompletionViaFormalLimits X) :=
  CompletionViaFormalLimits.metricSpace (X := X)

/-- Every sequence in the quotient has a sequence of Cauchy representatives. -/
lemma CompletionViaFormalLimits.exists_representatives (X : Type u) [MetricSpace X]
    (u : ℕ → CompletionViaFormalLimits X) :
    ∃ x : ℕ → FormalLimit X,
      ∀ n, u n = Quotient.mk (FormalLimitSetoid (X := X)) (x n) := by
  classical
  refine ⟨fun n => Quotient.out (u n), ?_⟩
  intro n
  simpa using (Quotient.out_eq (u n)).symm

/-- Reindexing a Cauchy sequence by a strictly increasing map gives a Cauchy sequence. -/
def FormalLimit.reindex (X : Type u) [MetricSpace X] (z : FormalLimit X)
    {m : ℕ → ℕ} (hm : StrictMono m) : FormalLimit X :=
  ⟨fun n => z.1 (m n), z.2.comp_tendsto hm.tendsto_atTop⟩

/-- The value of a reindexed formal limit is the original value at the new index. -/
lemma FormalLimit.reindex_apply (X : Type u) [MetricSpace X] (z : FormalLimit X)
    {m : ℕ → ℕ} (hm : StrictMono m) (n : ℕ) :
    (FormalLimit.reindex X z hm).1 n = z.1 (m n) := rfl

/-- A formal limit is equivalent to any strictly monotone reindexing. -/
lemma FormalLimitRel.reindex (X : Type u) [MetricSpace X]
    (z : FormalLimit X) {m : ℕ → ℕ} (hm : StrictMono m) :
    FormalLimitRel (X := X) z
      (FormalLimit.reindex X z hm) := by
  have hz : CauchySeq z.1 := z.2
  have hz' := Metric.cauchySeq_iff.1 hz
  refine (Metric.tendsto_atTop.2 ?_)
  intro ε hε
  rcases hz' ε hε with ⟨N, hN⟩
  have htendsto : Tendsto m atTop atTop := hm.tendsto_atTop
  rcases (tendsto_atTop_atTop.1 htendsto N) with ⟨K, hK⟩
  refine ⟨max N K, ?_⟩
  intro n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnK : K ≤ n := le_trans (le_max_right _ _) hn
  have hmN : N ≤ m n := hK n hnK
  have hdist : Dist.dist (z.1 n) (z.1 (m n)) < ε := hN n hnN (m n) hmN
  simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using! hdist

/-- If the formal-limit distance is below `r`, then pointwise distances are eventually below `r`. -/
lemma FormalLimit.eventually_dist_lt (X : Type u) [MetricSpace X]
    {x y : FormalLimit X} {r : ℝ}
    (h : FormalLimit.dist (X := X) x y < r) :
    ∃ N, ∀ n ≥ N, Dist.dist (x.1 n) (y.1 n) < r := by
  have hlim :
      Tendsto (fun n => Dist.dist (x.1 n) (y.1 n)) atTop
        (nhds (FormalLimit.dist (X := X) x y)) := by
    exact FormalLimit.tendsto_dist (X := X) x y
  have hε :
      0 < r - FormalLimit.dist (X := X) x y := by
    exact sub_pos.mpr h
  rcases (Metric.tendsto_atTop.1 hlim)
      (r - FormalLimit.dist (X := X) x y) hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  have hdist :
      Dist.dist (Dist.dist (x.1 n) (y.1 n))
          (FormalLimit.dist (X := X) x y) <
        r - FormalLimit.dist (X := X) x y := hN n hn
  have hdist' :
      |Dist.dist (x.1 n) (y.1 n) -
          FormalLimit.dist (X := X) x y| <
        r - FormalLimit.dist (X := X) x y := by
    simpa [Real.dist_eq] using hdist
  have hupper :
      Dist.dist (x.1 n) (y.1 n) -
          FormalLimit.dist (X := X) x y <
        r - FormalLimit.dist (X := X) x y := (abs_lt.1 hdist').2
  linarith

/-- Successive geometric distance bounds yield a monotone diagonal index controlling distances between representatives and their Cauchy tails. -/
lemma CompletionViaFormalLimits.exists_diagonal_index (X : Type u) [MetricSpace X]
    {u : ℕ → CompletionViaFormalLimits X} {m : ℕ → ℕ}
    {x : ℕ → FormalLimit X}
    (hx : ∀ n, u (m n) = Quotient.mk (FormalLimitSetoid (X := X)) (x n))
    (hsmall : ∀ n, Dist.dist (u (m n)) (u (m (n + 1))) < (1 / 2 : ℝ) ^ (n + 2)) :
    ∃ k : ℕ → ℕ, Monotone k ∧
      (∀ n, ∀ j ≥ k n, Dist.dist ((x n).1 j) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2)) ∧
      (∀ n, ∀ j ≥ k n,
        Dist.dist ((x (n + 1)).1 (k n)) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2)) := by
  classical
  let r : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 2)
  have hdist_rep :
      ∀ n, FormalLimit.dist (X := X) (x n) (x (n + 1)) < r n := by
    intro n
    have hsmall' :
        completionViaFormalLimitsDist X (u (m n)) (u (m (n + 1))) < r n := by
      simpa [r] using! hsmall n
    simpa [completionViaFormalLimitsDist, hx n, hx (n + 1)] using! hsmall'
  let N1 : ℕ → ℕ := fun n =>
    Classical.choose
      (FormalLimit.eventually_dist_lt (X := X)
        (x := x n) (y := x (n + 1)) (r := r n) (hdist_rep n))
  have hN1 :
      ∀ n, ∀ j ≥ N1 n, Dist.dist ((x n).1 j) ((x (n + 1)).1 j) < r n := by
    intro n
    exact Classical.choose_spec
      (FormalLimit.eventually_dist_lt (X := X)
        (x := x n) (y := x (n + 1)) (r := r n) (hdist_rep n))
  have hrpos : ∀ n, 0 < r n := by
    intro n
    have hhalf : (0 : ℝ) < (1 / 2 : ℝ) := by
      norm_num
    exact pow_pos hhalf (n + 2)
  have hCauchy : ∀ n, CauchySeq (x (n + 1)).1 := by
    intro n
    exact (x (n + 1)).2
  have hCauchy' :
      ∀ n, ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ k ≥ N,
        Dist.dist ((x (n + 1)).1 j) ((x (n + 1)).1 k) < ε := by
    intro n
    exact (Metric.cauchySeq_iff).1 (hCauchy n)
  let N2 : ℕ → ℕ := fun n => Classical.choose (hCauchy' n (r n) (hrpos n))
  have hN2 :
      ∀ n, ∀ j ≥ N2 n, ∀ k ≥ N2 n,
        Dist.dist ((x (n + 1)).1 j) ((x (n + 1)).1 k) < r n := by
    intro n
    exact Classical.choose_spec (hCauchy' n (r n) (hrpos n))
  let k : ℕ → ℕ :=
    Nat.rec (max (N1 0) (N2 0))
      (fun n kn => max kn (max (N1 (n + 1)) (N2 (n + 1))))
  have hk_step : ∀ n, k n ≤ k (n + 1) := by
    intro n
    have hle : k n ≤ max (k n) (max (N1 (n + 1)) (N2 (n + 1))) := le_max_left _ _
    simpa [k] using hle
  have hkmono : Monotone k := monotone_nat_of_le_succ hk_step
  have hk_ge_N1 : ∀ n, N1 n ≤ k n := by
    intro n
    cases n with
    | zero =>
        simp [k]
    | succ n =>
        have hle : N1 (n + 1) ≤ max (k n) (max (N1 (n + 1)) (N2 (n + 1))) := by
          exact le_trans (le_max_left _ _) (le_max_right _ _)
        simpa [k] using hle
  have hk_ge_N2 : ∀ n, N2 n ≤ k n := by
    intro n
    cases n with
    | zero =>
        simp [k]
    | succ n =>
        have hle : N2 (n + 1) ≤ max (k n) (max (N1 (n + 1)) (N2 (n + 1))) := by
          exact le_trans (le_max_right _ _) (le_max_right _ _)
        simpa [k] using hle
  refine ⟨k, hkmono, ?_, ?_⟩
  · intro n j hj
    have hN1' : N1 n ≤ j := le_trans (hk_ge_N1 n) hj
    exact hN1 n j hN1'
  · intro n j hj
    have hN2' : N2 n ≤ k n := hk_ge_N2 n
    have hN2j : N2 n ≤ j := le_trans hN2' hj
    exact hN2 n (k n) hN2' j hN2j

/-- A diagonal sequence with monotone indices is Cauchy when successive representatives and their tails satisfy geometric distance bounds. -/
lemma FormalLimit.cauchySeq_diagonal (X : Type u) [MetricSpace X]
    {x : ℕ → FormalLimit X} {k : ℕ → ℕ} (hkmono : Monotone k)
    (hA : ∀ n, ∀ j ≥ k n,
      Dist.dist ((x n).1 j) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2))
    (hB : ∀ n, ∀ j ≥ k n,
      Dist.dist ((x (n + 1)).1 (k n)) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2)) :
    CauchySeq (fun n => (x n).1 (k n)) := by
  have hhalf : (1 / 2 : ℝ) < 1 := by
    norm_num
  have hdist_le :
      ∀ n, Dist.dist ((x n).1 (k n)) ((x (n + 1)).1 (k (n + 1))) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    have hkn : k n ≤ k (n + 1) := hkmono (Nat.le_succ n)
    have hA' : Dist.dist ((x n).1 (k n)) ((x (n + 1)).1 (k n)) < (1 / 2 : ℝ) ^ (n + 2) :=
      hA n (k n) (le_rfl)
    have hB' :
        Dist.dist ((x (n + 1)).1 (k n)) ((x (n + 1)).1 (k (n + 1))) <
          (1 / 2 : ℝ) ^ (n + 2) := by
      simpa using hB n (k (n + 1)) hkn
    have htri :
        Dist.dist ((x n).1 (k n)) ((x (n + 1)).1 (k (n + 1))) ≤
          Dist.dist ((x n).1 (k n)) ((x (n + 1)).1 (k n)) +
            Dist.dist ((x (n + 1)).1 (k n)) ((x (n + 1)).1 (k (n + 1))) :=
      _root_.dist_triangle _ _ _
    have hsum :
        Dist.dist ((x n).1 (k n)) ((x (n + 1)).1 (k n)) +
          Dist.dist ((x (n + 1)).1 (k n)) ((x (n + 1)).1 (k (n + 1))) <
            2 * (1 / 2 : ℝ) ^ (n + 2) := by
      linarith [hA', hB']
    have hlt :
        Dist.dist ((x n).1 (k n)) ((x (n + 1)).1 (k (n + 1))) <
          2 * (1 / 2 : ℝ) ^ (n + 2) := lt_of_le_of_lt htri hsum
    have hpow :
        2 * (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ (n + 1) := by
      calc
        2 * (1 / 2 : ℝ) ^ (n + 2) =
            2 * ((1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ)) := by
          simp [pow_succ]
        _ = (1 / 2 : ℝ) ^ (n + 1) * ((1 / 2 : ℝ) * 2) := by
          ring
        _ = (1 / 2 : ℝ) ^ (n + 1) := by
          have htwo : (1 / 2 : ℝ) * 2 = 1 := by
            norm_num
          simp [htwo, mul_assoc, mul_left_comm, mul_comm]
    have hlt' :
        Dist.dist ((x n).1 (k n)) ((x (n + 1)).1 (k (n + 1))) < (1 / 2 : ℝ) ^ (n + 1) := by
      calc
        Dist.dist ((x n).1 (k n)) ((x (n + 1)).1 (k (n + 1))) <
            2 * (1 / 2 : ℝ) ^ (n + 2) := hlt
        _ = (1 / 2 : ℝ) ^ (n + 1) := hpow
    exact le_of_lt hlt'
  refine cauchySeq_of_le_geometric (r := (1 / 2 : ℝ)) (C := (1 / 2 : ℝ)) hhalf ?_
  intro n
  have hdist : Dist.dist ((x n).1 (k n)) ((x (n + 1)).1 (k (n + 1))) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
    hdist_le n
  simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hdist


/-- A subsequence with representatives satisfying geometric tail bounds converges to the
class of the Cauchy diagonal selected by a monotone index. -/
private lemma CompletionViaFormalLimits.tendsto_subseq_diagonal (X : Type u) [MetricSpace X]
    {u : ℕ → CompletionViaFormalLimits X} {m : ℕ → ℕ}
    {x : ℕ → FormalLimit X}
    (hx : ∀ n, u (m n) = Quotient.mk (FormalLimitSetoid (X := X)) (x n))
    {k : ℕ → ℕ} (hkmono : Monotone k)
    (hA : ∀ n, ∀ j ≥ k n,
      Dist.dist ((x n).1 j) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2))
    (hB : ∀ n, ∀ j ≥ k n,
      Dist.dist ((x (n + 1)).1 (k n)) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2))
    (hy : CauchySeq (fun n => (x n).1 (k n))) :
    Tendsto (fun n => u (m n)) atTop
      (nhds
        (Quotient.mk (FormalLimitSetoid (X := X))
          ⟨fun n => (x n).1 (k n), hy⟩)) := by
  classical
  let y : ℕ → X := fun n => (x n).1 (k n)
  let L : CompletionViaFormalLimits X :=
    Quotient.mk (FormalLimitSetoid (X := X)) ⟨y, hy⟩
  have hy' : CauchySeq y := hy
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  have hε8 : 0 < ε / 8 := by
    linarith
  rcases pow_half_eventually_lt (ε / 8) hε8 with ⟨N1, hN1⟩
  have hyc' := (Metric.cauchySeq_iff).1 hy'
  rcases hyc' (ε / 8) hε8 with ⟨N2, hN2⟩
  refine ⟨max N1 N2, ?_⟩
  intro n hn
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
  let J := max (k n) N2
  have hJk : k n ≤ J := le_max_left _ _
  have hJN2 : N2 ≤ J := le_max_right _ _
  have hbound : ∀ j ≥ J, Dist.dist ((x n).1 j) (y j) < ε / 2 := by
    intro j hj
    have hjk : k n ≤ j := le_trans hJk hj
    have hjN2 : N2 ≤ j := le_trans hJN2 hj
    have hrn : (1 / 2 : ℝ) ^ (n + 2) < ε / 8 :=
      hN1 (n + 2) (hn1.trans (Nat.le_add_right n 2))
    have hA' :
        Dist.dist ((x n).1 j) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2) := hA n j hjk
    have hB1 :
        Dist.dist ((x (n + 1)).1 j) ((x (n + 1)).1 (k n)) < (1 / 2 : ℝ) ^ (n + 2) := by
      simpa [_root_.dist_comm] using hB n j hjk
    have hkn : k n ≤ k (n + 1) := hkmono (Nat.le_succ n)
    have hB2 :
        Dist.dist ((x (n + 1)).1 (k n)) (y (n + 1)) < (1 / 2 : ℝ) ^ (n + 2) := by
      simpa [y] using hB n (k (n + 1)) hkn
    have hY :
        Dist.dist (y (n + 1)) (y j) < ε / 8 := by
      have hn2' : N2 ≤ n + 1 := le_trans hn2 (Nat.le_succ n)
      exact hN2 (n + 1) hn2' j hjN2
    have htri1 :
        Dist.dist ((x n).1 j) (y j) ≤
          Dist.dist ((x n).1 j) ((x (n + 1)).1 j) +
            Dist.dist ((x (n + 1)).1 j) (y j) :=
      _root_.dist_triangle _ _ _
    have htri2 :
        Dist.dist ((x (n + 1)).1 j) (y j) ≤
          Dist.dist ((x (n + 1)).1 j) ((x (n + 1)).1 (k n)) +
            Dist.dist ((x (n + 1)).1 (k n)) (y j) :=
      _root_.dist_triangle _ _ _
    have htri3 :
        Dist.dist ((x (n + 1)).1 (k n)) (y j) ≤
          Dist.dist ((x (n + 1)).1 (k n)) (y (n + 1)) +
            Dist.dist (y (n + 1)) (y j) :=
      _root_.dist_triangle _ _ _
    have htri_all :
        Dist.dist ((x n).1 j) (y j) ≤
          Dist.dist ((x n).1 j) ((x (n + 1)).1 j) +
            Dist.dist ((x (n + 1)).1 j) ((x (n + 1)).1 (k n)) +
              Dist.dist ((x (n + 1)).1 (k n)) (y (n + 1)) +
                Dist.dist (y (n + 1)) (y j) := by
      linarith [htri1, htri2, htri3]
    have hsum :
        Dist.dist ((x n).1 j) (y j) <
          (1 / 2 : ℝ) ^ (n + 2) +
            (1 / 2 : ℝ) ^ (n + 2) +
              (1 / 2 : ℝ) ^ (n + 2) + ε / 8 := by
      have hsum' :
          Dist.dist ((x n).1 j) ((x (n + 1)).1 j) +
              Dist.dist ((x (n + 1)).1 j) ((x (n + 1)).1 (k n)) +
                Dist.dist ((x (n + 1)).1 (k n)) (y (n + 1)) +
                  Dist.dist (y (n + 1)) (y j) <
            (1 / 2 : ℝ) ^ (n + 2) +
              (1 / 2 : ℝ) ^ (n + 2) +
                (1 / 2 : ℝ) ^ (n + 2) + ε / 8 := by
        linarith [hA', hB1, hB2, hY]
      exact lt_of_le_of_lt htri_all hsum'
    have hfinal : Dist.dist ((x n).1 j) (y j) < ε / 2 := by
      linarith [hsum, hrn]
    exact hfinal
  have hle : ∀ᶠ j in atTop, Dist.dist ((x n).1 j) (y j) ≤ ε / 2 := by
    refine (eventually_atTop.2 ?_)
    refine ⟨J, ?_⟩
    intro j hj
    exact le_of_lt (hbound j hj)
  have hlim :
      Tendsto (fun j => Dist.dist ((x n).1 j) (y j)) atTop
        (nhds (FormalLimit.dist (X := X) (x n) ⟨y, hy⟩)) := by
    exact FormalLimit.tendsto_dist (X := X) (x n) ⟨y, hy⟩
  have hle' :
      FormalLimit.dist (X := X) (x n) ⟨y, hy⟩ ≤ ε / 2 := by
    exact tendsto_le_of_eventuallyLE hlim (tendsto_const_nhds) hle
  have hdist_le :
      completionViaFormalLimitsDist X (u (m n)) L ≤ ε / 2 := by
    simpa [completionViaFormalLimitsDist, hx n, L, y] using hle'
  have hdist_lt : completionViaFormalLimitsDist X (u (m n)) L < ε := by
    have hhalf : ε / 2 < ε := by
      linarith
    exact lt_of_le_of_lt hdist_le hhalf
  simpa [L] using! hdist_lt

/-- The quotient of Cauchy sequences with the limit-of-pointwise-distances metric is
complete. -/
instance CompletionViaFormalLimits.completeSpace (X : Type u) [MetricSpace X] :
    CompleteSpace (CompletionViaFormalLimits X) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto ?_
  intro u hu
  obtain ⟨m, hm, hbound⟩ := Metric.exists_subseq_bounded_of_cauchySeq u hu
    (fun n => (1 / 2 : ℝ) ^ (n + 2)) (fun n => pow_pos one_half_pos (n + 2))
  have hdist (n : ℕ) : Dist.dist (u (m n)) (u (m (n + 1))) < (1 / 2 : ℝ) ^ (n + 2) := by
    simpa only [_root_.dist_comm] using hbound n (m (n + 1)) (hm.monotone (Nat.le_succ n))
  rcases CompletionViaFormalLimits.exists_representatives X (fun n => u (m n))
      with ⟨x, hx⟩
  rcases CompletionViaFormalLimits.exists_diagonal_index (X := X) (u := u) (m := m) (x := x) hx hdist
      with ⟨k, hkmono, hA, hB⟩
  have hy : CauchySeq (fun n => (x n).1 (k n)) :=
    FormalLimit.cauchySeq_diagonal (X := X) (x := x) (k := k) hkmono hA hB
  let L : CompletionViaFormalLimits X :=
    Quotient.mk (FormalLimitSetoid (X := X)) ⟨fun n => (x n).1 (k n), hy⟩
  have hsub :
      Tendsto (fun n => u (m n)) atTop (nhds L) := by
    simpa [L] using
      (CompletionViaFormalLimits.tendsto_subseq_diagonal (X := X) (u := u) (m := m)
        (x := x) hx (k := k) hkmono hA hB hy)
  have hfull : Tendsto u atTop (nhds L) :=
    tendsto_nhds_of_cauchySeq_of_subseq hu hm.tendsto_atTop hsub
  exact ⟨L, hfull⟩

/-- The canonical map `X →` formal-limit completion, sending `x` to the constant sequence. -/
def CompletionViaFormalLimits.iota (X : Type u) [MetricSpace X] :
    X → CompletionViaFormalLimits X :=
  fun x =>
    Quotient.mk (FormalLimitSetoid (X := X))
      ⟨fun _ : ℕ => x, cauchySeq_const x⟩

/-- The canonical map into the formal completion preserves distances. -/
lemma CompletionViaFormalLimits.dist_iota {X : Type u} [MetricSpace X] (x y : X) :
    Dist.dist x y =
      completionViaFormalLimitsDist X (CompletionViaFormalLimits.iota X x)
        (CompletionViaFormalLimits.iota X y) := by
  have hcy : CauchySeq (fun _ : ℕ => Dist.dist x y) := by
    simpa using
      (cauchySeq_const (x := Dist.dist x y) : CauchySeq (fun _ : ℕ => Dist.dist x y))
  have hlim :
      Tendsto (fun _ : ℕ => Dist.dist x y) atTop
        (nhds (limUnder atTop (fun _ : ℕ => Dist.dist x y))) :=
    CauchySeq.tendsto_limUnder hcy
  have hconst :
      Tendsto (fun _ : ℕ => Dist.dist x y) atTop (nhds (Dist.dist x y)) := by
    simpa using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => Dist.dist x y) atTop (nhds (Dist.dist x y)))
  have hlim_eq : limUnder atTop (fun _ : ℕ => Dist.dist x y) = Dist.dist x y :=
    tendsto_nhds_unique hlim hconst
  have hdist_eq :
      FormalLimit.dist (X := X)
          ⟨fun _ : ℕ => x, cauchySeq_const x⟩
          ⟨fun _ : ℕ => y, cauchySeq_const y⟩ = Dist.dist x y := by
    simpa [FormalLimit.dist] using! hlim_eq
  simp [completionViaFormalLimitsDist, CompletionViaFormalLimits.iota, hdist_eq]

/-- The canonical embedding into the formal completion is an isometry. -/
theorem CompletionViaFormalLimits.isometry_iota {X : Type u} [MetricSpace X] :
    Isometry (CompletionViaFormalLimits.iota X) := by
  refine (isometry_iff_dist_eq).2 ?_
  intro x y
  simpa using! (CompletionViaFormalLimits.dist_iota (X := X) x y).symm

/-- Equality in `X` is equivalent to equality in the formal completion via `iota`. -/
lemma CompletionViaFormalLimits.iota_eq_iff {X : Type u} [MetricSpace X] (x y : X) :
    x = y ↔ CompletionViaFormalLimits.iota X x = CompletionViaFormalLimits.iota X y :=
  ⟨congrArg (CompletionViaFormalLimits.iota X),
    fun h => (CompletionViaFormalLimits.isometry_iota (X := X)).injective h⟩

/-- Each formal limit class lies in the closure of the canonical image of the metric space. -/
private lemma CompletionViaFormalLimits.mk_mem_closure_range_iota {X : Type u} [MetricSpace X]
    (x : FormalLimit X) :
    Quotient.mk (FormalLimitSetoid (X := X)) x ∈
      closure (Set.range (CompletionViaFormalLimits.iota X)) := by
  classical
  let q : CompletionViaFormalLimits X :=
    Quotient.mk (FormalLimitSetoid (X := X)) x
  have hq : q ∈ closure (Set.range (CompletionViaFormalLimits.iota X)) := by
    refine (Metric.mem_closure_iff).2 ?_
    intro ε hε
    rcases (Metric.cauchySeq_iff).1 x.2 with hx
    have hε' : 0 < ε / 2 := by
      linarith
    rcases hx (ε / 2) hε' with ⟨N, hN⟩
    refine ⟨CompletionViaFormalLimits.iota X (x.1 N), ?_, ?_⟩
    · exact ⟨x.1 N, rfl⟩
    let zN : FormalLimit X :=
      ⟨fun _ : ℕ => x.1 N, cauchySeq_const (x.1 N)⟩
    have hle : ∀ᶠ n in atTop, Dist.dist (x.1 n) (x.1 N) ≤ ε / 2 := by
      refine (eventually_atTop.2 ?_)
      refine ⟨N, ?_⟩
      intro n hn
      have hdist' : Dist.dist (x.1 N) (x.1 n) < ε / 2 := hN N (le_rfl) n hn
      have hdist : Dist.dist (x.1 n) (x.1 N) < ε / 2 := by
        simpa [_root_.dist_comm] using hdist'
      exact le_of_lt hdist
    have hlim :
        Tendsto (fun n : ℕ => Dist.dist (x.1 n) (x.1 N)) atTop
          (nhds (FormalLimit.dist (X := X) x zN)) := by
      exact FormalLimit.tendsto_dist (X := X) x zN
    have hle' :
        FormalLimit.dist (X := X) x zN ≤ ε / 2 := by
      exact tendsto_le_of_eventuallyLE hlim (tendsto_const_nhds) hle
    have hdist_le :
        completionViaFormalLimitsDist X q
          (CompletionViaFormalLimits.iota X (x.1 N)) ≤ ε / 2 := by
      simpa [completionViaFormalLimitsDist, CompletionViaFormalLimits.iota, zN, q] using hle'
    have hhalf : ε / 2 < ε := by
      linarith
    have hdist_lt :
        completionViaFormalLimitsDist X q
          (CompletionViaFormalLimits.iota X (x.1 N)) < ε := by
      exact lt_of_le_of_lt hdist_le hhalf
    change
        completionViaFormalLimitsDist X q
          (CompletionViaFormalLimits.iota X (x.1 N)) < ε
    exact hdist_lt
  simpa [q] using! hq

/-- The canonical map into the formal-limit completion has dense range. -/
theorem CompletionViaFormalLimits.denseRange_iota (X : Type u) [MetricSpace X] :
    DenseRange (CompletionViaFormalLimits.iota X) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  exact CompletionViaFormalLimits.mk_mem_closure_range_iota (X := X) x

/-- A Cauchy sequence converging in the metric space is equivalent to the constant
sequence at its limit. -/
private lemma FormalLimitRel.const_of_tendsto {X : Type u} [MetricSpace X]
    (x : ℕ → X) {x0 : X} (hx : CauchySeq x) (hlim : Tendsto x atTop (nhds x0)) :
    FormalLimitRel (X := X) ⟨x, hx⟩
      ⟨fun _ : ℕ => x0, cauchySeq_const x0⟩ := by
  have hdist : Tendsto (fun n => Dist.dist (x n) x0) atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp hlim
  simpa [FormalLimitRel] using hdist

/-- A convergent Cauchy sequence has formal-limit class equal to the embedded limit. -/
theorem CompletionViaFormalLimits.limit_eq_iota {X : Type u} [MetricSpace X] (x : ℕ → X) {x0 : X}
    (hx : CauchySeq x) (hlim : Tendsto x atTop (nhds x0)) :
    Quotient.mk (FormalLimitSetoid (X := X)) ⟨x, hx⟩ = CompletionViaFormalLimits.iota X x0 := by
  have hrel :
      FormalLimitRel (X := X) ⟨x, hx⟩
        ⟨fun _ : ℕ => x0, cauchySeq_const x0⟩ :=
    FormalLimitRel.const_of_tendsto (x := x) (x0 := x0) hx hlim
  have hquot :
      Quotient.mk (FormalLimitSetoid (X := X)) ⟨x, hx⟩ =
        Quotient.mk (FormalLimitSetoid (X := X))
          ⟨fun _ : ℕ => x0, cauchySeq_const x0⟩ :=
    Quotient.sound hrel
  simpa [CompletionViaFormalLimits.iota] using hquot

/-- Every metric space has a complete metric space in the same universe with a dense
isometric embedding from the original space. -/
theorem MetricSpace.exists_completion (X : Type u) [MetricSpace X] :
    ∃ (Xbar : Type u) (inst : MetricSpace Xbar),
      @CompleteSpace Xbar inst.toPseudoMetricSpace.toUniformSpace ∧
        ∃ iota : X → Xbar,
          @Isometry X Xbar inferInstance inst.toPseudoMetricSpace.toPseudoEMetricSpace iota ∧
          @DenseRange Xbar inst.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace X iota := by
  refine ⟨CompletionViaFormalLimits X, CompletionViaFormalLimits.metricSpace X, ?_⟩
  refine And.intro ?_ ?_
  · exact CompletionViaFormalLimits.completeSpace (X := X)
  · refine ⟨CompletionViaFormalLimits.iota X, ?_, ?_⟩
    · exact CompletionViaFormalLimits.isometry_iota (X := X)
    · exact CompletionViaFormalLimits.denseRange_iota (X := X)

end
