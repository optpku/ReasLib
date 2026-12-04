/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import ReasLib.Probability.Distributions.RealRademacher
public import ReasLib.Probability.Independence.IID
public import ReasLib.Probability.Process.PartialSum
public import ReasLib.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact upper tails of Rademacher sums

For `n` independent symmetric signs, the sum is twice the number of
positive signs minus `n`. For `x ≥ 0`, the probability that the sum is
at least `n * x` is therefore `2⁻ⁿ` times the sum of the binomial
coefficients from `⌈n * (1 + x) / 2⌉` through `n`. The proof counts
sign patterns on the uniform Boolean cube.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- The `n`-fold Rademacher product law is the pushforward of the
uniform Boolean cube under the coordinatewise sign map. -/
private theorem rademacherPrefix_eq_uniformBoolCube (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ rademacherRealMeasure) =
      Measure.map (fun b : Fin n → Bool ↦ fun i : Fin n ↦ if b i then (1 : ℝ) else -1)
        (Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)) := by
  -- Proof comment: each coordinate marginal is already the Bool-sign pushforward, so the whole
  -- product is the coordinatewise pushforward of the uniform Boolean cube.
  rw [Measure.pi_map_pi
    (μ := fun _ : Fin n ↦ (PMF.uniformOnFintype Bool).toMeasure)
    (f := fun _ : Fin n ↦ fun b : Bool ↦ if b then (1 : ℝ) else -1)
    (hμ := by
      intro i
      rw [← rademacherRealMeasure_eq_uniformBoolMap]
      refine @IsFiniteMeasure.toSigmaFinite _ _ _ ⟨?_⟩
      rw [instIsProbabilityMeasureRademacherRealMeasure.measure_univ]
      exact ENNReal.one_lt_top)
    (fun _ ↦ (measurable_of_countable _).aemeasurable)]
  congr 1
  funext i
  exact rademacherRealMeasure_eq_uniformBoolMap

/-- The `true` coordinates of a Boolean word. -/
private def trueCoordinates {n : ℕ} (b : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ b i

/-- The characteristic word of a finite subset recovers that subset as
its `true` coordinates. -/
private theorem trueCoordinates_characteristic {n : ℕ} (s : Finset (Fin n)) :
    trueCoordinates (fun i ↦ decide (i ∈ s)) = s := by
  -- Proof comment: a coordinate is marked `true` exactly when it belongs to the chosen subset.
  ext i
  simp [trueCoordinates]

/-- Boolean words with exactly `k` true coordinates are counted by
`Nat.choose n k`. -/
private theorem card_boolWords_trueCount_eq_choose (n k : ℕ) :
    Fintype.card {b : Fin n → Bool // (trueCoordinates b).card = k} = Nat.choose n k := by
  classical
  -- Proof comment: identify a Boolean word with the finite subset of its `true` coordinates.
  calc
    Fintype.card {b : Fin n → Bool // (trueCoordinates b).card = k}
        = Fintype.card {s : Finset (Fin n) // s.card = k} := by
            refine Fintype.card_congr ?_
            refine
              { toFun := fun b ↦ ⟨trueCoordinates b.1, b.2⟩
                invFun := fun s ↦ ⟨fun i ↦ decide (i ∈ s.1), ?_⟩
                left_inv := ?_
                right_inv := ?_ }
            · simpa [trueCoordinates_characteristic] using s.2
            · intro b
              apply Subtype.ext
              funext i
              by_cases hbi : b.1 i
              · simp [trueCoordinates, hbi]
              · simp [trueCoordinates, hbi]
            · intro s
              apply Subtype.ext
              exact trueCoordinates_characteristic s.1
    _ = Nat.choose n k := by
          simp

/-- The Boolean sign sum equals `2 * (# true coordinates) - n`. -/
private theorem boolSignSum_eq_two_mul_card_trueCoordinates_sub {n : ℕ} (b : Fin n → Bool) :
    (∑ i : Fin n, (if b i then (1 : ℝ) else -1)) = 2 * (trueCoordinates b).card - n := by
  -- Proof comment: rewrite each sign as `(if b i then 2 else 0) - 1`, then sum the indicator part
  -- over the `true` coordinates.
  calc
    (∑ i : Fin n, (if b i then (1 : ℝ) else -1))
        = ∑ i : Fin n, ((if b i then (2 : ℝ) else 0) - 1) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            by_cases hbi : b i <;> norm_num [hbi]
    _ = (∑ i : Fin n, (if b i then (2 : ℝ) else 0)) - ∑ i : Fin n, (1 : ℝ) := by
          rw [Finset.sum_sub_distrib]
    _ = 2 * (trueCoordinates b).card - n := by
          have hTwo :
              (∑ i : Fin n, (if b i then (2 : ℝ) else 0)) =
                2 * ∑ i : Fin n, (if b i then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro i hi
            by_cases hbi : b i <;> simp [hbi]
          rw [hTwo]
          simp [trueCoordinates, Finset.sum_boole, sub_eq_add_neg]

/-- The Boolean-sign upper-tail event is equivalent to a lower bound on
the number of `true` coordinates. -/
private theorem boolSignSum_ge_iff_ceil_le_trueCount {n : ℕ} {x : ℝ} (b : Fin n → Bool) :
    x * n ≤ ∑ i : Fin n, (if b i then (1 : ℝ) else -1) ↔
      Nat.ceil (((n : ℝ) * (1 + x)) / 2) ≤ (trueCoordinates b).card := by
  -- Proof comment: substitute the sign-sum identity and solve the remaining affine inequality for
  -- the integer count `# {i | b i = true}`.
  rw [boolSignSum_eq_two_mul_card_trueCoordinates_sub]
  constructor
  · intro h
    refine Nat.ceil_le.2 ?_
    nlinarith
  · intro h
    have h' : (((n : ℝ) * (1 + x)) / 2) ≤ (trueCoordinates b).card := Nat.ceil_le.mp h
    nlinarith

/-- The partial sum of the first `n` Rademacher coordinates has the same
law as the Boolean-cube sign sum. -/
private theorem rademacherPartialSum_hasLaw_boolSignSum
    (hX_iid : IsIID X P)
    (hX0_law : HasLaw (X 0) rademacherRealMeasure P)
    (n : ℕ) :
    HasLaw (partialSum X n)
      (Measure.map (fun b : Fin n → Bool ↦ ∑ i : Fin n, (if b i then (1 : ℝ) else -1))
        (Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure))) P := by
  let cube : Measure (Fin n → Bool) :=
    Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)
  let signVec : (Fin n → Bool) → Fin n → ℝ := fun b i ↦ if b i then (1 : ℝ) else -1
  let sumVec : (Fin n → ℝ) → ℝ := fun z ↦ ∑ i : Fin n, z i
  let prefixVec : Ω → Fin n → ℝ := fun ω i ↦ X i.1 ω
  -- Independence restricts to `Fin n`, and each coordinate inherits the law of `X 0`.
  have hPrefix : HasLaw prefixVec (Measure.pi fun _ : Fin n ↦ rademacherRealMeasure) P :=
    (hX_iid.iIndepFun.precomp Fin.val_injective).hasLaw_pi
      (fun i : Fin n ↦ (hX_iid.identDistrib 0 i.val).hasLaw hX0_law)
  have hSumLaw :
      HasLaw sumVec
        (Measure.map sumVec (Measure.pi fun _ : Fin n ↦ rademacherRealMeasure))
        (Measure.pi fun _ : Fin n ↦ rademacherRealMeasure) := by
    -- Proof comment: the finite sum map has the pushforward law attached to the product measure by
    -- definition.
    exact ⟨by fun_prop, rfl⟩
  have hComposite :
      HasLaw (sumVec ∘ prefixVec)
        (Measure.map sumVec (Measure.pi fun _ : Fin n ↦ rademacherRealMeasure)) P :=
    HasLaw.comp hSumLaw hPrefix
  have hPartialEq : partialSum X n =ᵐ[P] sumVec ∘ prefixVec := by
    -- The composite `sumVec ∘ prefixVec` is the zero-based partial sum.
    refine Filter.EventuallyEq.of_eq ?_
    funext ω
    simp [sumVec, prefixVec, partialSum_apply, ← Fin.sum_univ_eq_sum_range]
  have hTarget :
      Measure.map sumVec (Measure.pi fun _ : Fin n ↦ rademacherRealMeasure) =
        Measure.map (fun b : Fin n → Bool ↦ ∑ i : Fin n, (if b i then (1 : ℝ) else -1)) cube := by
    -- Proof comment: rewrite the product Rademacher law through the Boolean cube and collapse the
    -- successive pushforwards.
    rw [rademacherPrefix_eq_uniformBoolCube (n := n)]
    rw [AEMeasurable.map_map_of_aemeasurable (μ := cube) (by fun_prop)
      (measurable_of_countable signVec).aemeasurable]
    rfl
  let hPartialLaw := hComposite.congr hPartialEq
  exact
    { aemeasurable := hPartialLaw.aemeasurable
      map_eq := by
        rw [hPartialLaw.map_eq, hTarget] }

/-- The upper-tail event can be rewritten as a Boolean-cube mass before
the counting step. -/
private theorem rademacherUpperTail_eq_boolCubeMass
    (hX_iid : IsIID X P)
    (hX0_law : HasLaw (X 0) rademacherRealMeasure P)
    (n : ℕ) (x : ℝ) :
    P {ω | x * n ≤ partialSum X n ω} =
      (Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure))
        {b : Fin n → Bool | x * n ≤ ∑ i : Fin n, (if b i then (1 : ℝ) else -1)} := by
  let cube : Measure (Fin n → Bool) :=
    Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)
  let signSum : (Fin n → Bool) → ℝ := fun b ↦ ∑ i : Fin n, (if b i then (1 : ℝ) else -1)
  have hLaw :=
    rademacherPartialSum_hasLaw_boolSignSum (P := P) (X := X) hX_iid hX0_law n
  have hsignSum_meas : Measurable signSum := measurable_of_countable signSum
  have hThresholdMeas : MeasurableSet (Set.Ici (x * n)) := measurableSet_Ici
  -- Proof comment: transport the partial-sum law to the Boolean cube and read the threshold event
  -- as a preimage under the explicit sign-sum map.
  calc
    P {ω | x * n ≤ partialSum X n ω}
        = P.map (partialSum X n) (Set.Ici (x * n)) := by
            change P ((partialSum X n) ⁻¹' Set.Ici (x * n)) =
              P.map (partialSum X n) (Set.Ici (x * n))
            rw [← Measure.map_apply_of_aemeasurable hLaw.aemeasurable hThresholdMeas]
    _ = Measure.map signSum cube (Set.Ici (x * n)) := by
          exact congrArg (fun ν : Measure ℝ ↦ ν (Set.Ici (x * n))) hLaw.map_eq
    _ = cube {b : Fin n → Bool | x * n ≤ ∑ i : Fin n, (if b i then (1 : ℝ) else -1)} := by
          rw [Measure.map_apply hsignSum_meas hThresholdMeas]
          rfl

/-- The Boolean-cube upper-tail event is exactly the corresponding
binomial choose tail. -/
private theorem boolCubeMass_eq_chooseTail {x : ℝ} (n : ℕ) (_hx : 0 ≤ x) :
    (Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure))
      {b : Fin n → Bool | x * n ≤ ∑ i : Fin n, (if b i then (1 : ℝ) else -1)} =
      ((2 : ENNReal) ^ n)⁻¹ *
        Finset.sum (Finset.Icc (Nat.ceil (((n : ℝ) * (1 + x)) / 2)) n)
          (fun k ↦ (Nat.choose n k : ENNReal)) := by
  -- Proof comment: the remaining step is the exact finite-counting partition of the Boolean cube
  -- by the number of `true` coordinates.
  classical
  let a : ℕ := Nat.ceil (((n : ℝ) * (1 + x)) / 2)
  let event : Set (Fin n → Bool) :=
    {b : Fin n → Bool | x * n ≤ ∑ i : Fin n, (if b i then (1 : ℝ) else -1)}
  let words : Finset (Fin n → Bool) := Finset.univ.filter fun b ↦ a ≤ (trueCoordinates b).card
  have hwords : ∀ b : Fin n → Bool, b ∈ words ↔ b ∈ event := by
    intro b
    simp [words, event, a, boolSignSum_ge_iff_ceil_le_trueCount]
  have hMapsTo :
      (words : Set (Fin n → Bool)).MapsTo
        (fun b ↦ (trueCoordinates b).card) (Finset.Icc a n : Set ℕ) := by
    intro b hb
    have hb' : a ≤ (trueCoordinates b).card := by
      simpa [words] using hb
    exact Finset.mem_Icc.mpr ⟨hb', by simpa using (Finset.card_le_univ (trueCoordinates b))⟩
  rw [pi_uniformBool_eq_uniformOfFintype]
  rw [PMF.toMeasure_uniformOnFintype_apply (s := event) event.toFinite.measurableSet]
  have hcardWords : (Fintype.card event : ENNReal) = words.card := by
    exact_mod_cast Fintype.card_of_finset' words hwords
  have hcount :
      (words.card : ENNReal) =
        Finset.sum (Finset.Icc a n)
          (fun k ↦ ((words.filter fun b ↦ (trueCoordinates b).card = k).card : ENNReal)) := by
    exact_mod_cast
      (Finset.card_eq_sum_card_fiberwise (s := words) (t := Finset.Icc a n)
        (f := fun b : Fin n → Bool ↦ (trueCoordinates b).card) hMapsTo)
  have hcardBool : (Fintype.card (Fin n → Bool) : ENNReal) = 2 ^ n := by
    simp
  rw [hcardWords, hcardBool, div_eq_mul_inv, hcount, mul_comm]
  refine congrArg (((2 : ENNReal) ^ n)⁻¹ * ·) ?_
  refine Finset.sum_congr rfl ?_
  intro k hk
  rcases Finset.mem_Icc.mp hk with ⟨hk_left, hk_right⟩
  have hfilter :
      words.filter fun b ↦ (trueCoordinates b).card = k =
        Finset.univ.filter fun b : Fin n → Bool ↦ (trueCoordinates b).card = k := by
    ext b
    by_cases hbk : (trueCoordinates b).card = k
    · have hmem : a ≤ (trueCoordinates b).card := by
        rw [hbk]
        exact hk_left
      constructor
      · intro hb
        have hb' : a ≤ (trueCoordinates b).card ∧ (trueCoordinates b).card = k := by
          simpa [Finset.mem_filter, words] using hb
        simpa [Finset.mem_filter] using hb'.2
      · intro hb
        have hb' : a ≤ (trueCoordinates b).card ∧ (trueCoordinates b).card = k := ⟨hmem, hbk⟩
        simpa [Finset.mem_filter, words] using hb'
    · constructor <;> intro hb <;> simp [Finset.mem_filter, words, hbk] at hb ⊢
  rw [hfilter]
  have hcardk :
      Fintype.card {b : Fin n → Bool // (trueCoordinates b).card = k} =
        (Finset.univ.filter fun b : Fin n → Bool ↦ (trueCoordinates b).card = k).card :=
    Fintype.card_ofFinset
      (p := {b : Fin n → Bool | (trueCoordinates b).card = k})
      (Finset.univ.filter fun b : Fin n → Bool ↦ (trueCoordinates b).card = k)
      (by intro b; simp)
  rw [← hcardk]
  exact_mod_cast card_boolWords_trueCount_eq_choose n k

/-- The probability that the sum of the first `n` i.i.d. real Rademacher variables is at least
`x * n`, for `x ≥ 0`, is `2⁻ⁿ` times the sum of the binomial coefficients from
`⌈n * (1 + x) / 2⌉₊` through `n`, inclusive. -/
theorem rademacherUpperTail_eq_chooseTail
    (hX_iid : IsIID X P)
    (hX0_law : HasLaw (X 0) rademacherRealMeasure P)
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    P {ω | x * n ≤ partialSum X n ω} =
      ((2 : ENNReal) ^ n)⁻¹ *
        Finset.sum (Finset.Icc (Nat.ceil (((n : ℝ) * (1 + x)) / 2)) n)
          (fun k ↦ (Nat.choose n k : ENNReal)) := by
  -- Proof comment: after transporting the event to the Boolean cube, the exact counting formula
  -- from `boolCubeMass_eq_chooseTail` finishes the rewrite.
  rw [rademacherUpperTail_eq_boolCubeMass (P := P) (X := X) hX_iid hX0_law n x]
  exact boolCubeMass_eq_chooseTail n hx

end ProbabilityTheory
