/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.Kernel.Irreducible
public import ReasLib.Probability.Process.Markov.Recurrence
public import ReasLib.Probability.RandomWalk.Lattice
public import ReasLib.Probability.PMF.Uniform
import ReasLib.Probability.Distributions.Rademacher
import ReasLib.Probability.Process.Markov.IrreducibleRecurrence
import Mathlib.Analysis.PSeries
import ReasLib.Analysis.SpecialFunctions.CentralBinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Recurrence of lattice convolution walks

For a lattice convolution walk the diagonal Green value is independent of
the starting point and is the sum of the return probabilities. Divergence
of this sum implies recurrence.

In two dimensions, the probability of returning to the origin in `2 * n`
steps of simple symmetric walk is the square of `choose (2 * n) n / 4 ^ n`.
The lower bound on this coefficient yields a divergent return series and
proves recurrence of the planar walk.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open MeasureTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

noncomputable section

namespace ProbabilityTheory

universe u

private theorem latticeKernelPow_row_eq_translate {d : ℕ} (ν : PMF (LatticePoint d))
    (n : ℕ) (x : LatticePoint d) :
    (Kernel.translate ν.toMeasure ^ n) x =
      Measure.dirac x ∗ (Kernel.translate ν.toMeasure ^ n) 0 := by
  let κ := Kernel.translate ν.toMeasure
  have hstep (n : ℕ) (y : LatticePoint d) :
      (κ ^ (n + 1)) y = (κ ^ n) y ∗ ν.toMeasure := by
    rw [show κ ^ (n + 1) = κ ∘ₖ (κ ^ n) by
      simpa [pow_one, Nat.one_add] using Kernel.pow_add κ 1 n, Kernel.comp_apply]
    exact Kernel.translate_comp_measure _ _
  induction n with
  | zero =>
      change Measure.dirac x = Measure.dirac x ∗ Measure.dirac 0
      simp
  | succ n ih =>
      change (κ ^ (n + 1)) x = Measure.dirac x ∗ (κ ^ (n + 1)) 0
      rw [hstep n x, hstep n 0, ih, Measure.conv_assoc]

/-- The diagonal Green value of a lattice convolution walk is the sum of its origin
return masses over all times, including time zero. -/
theorem latticeWalk_greenFunction_self_eq_tsum_originMass
    {Ω : Type u} [MeasurableSpace Ω] {d : ℕ} (ν : PMF (LatticePoint d))
    (P : LatticePoint d → ProbabilityMeasure Ω) (X : ℕ → Ω → LatticePoint d)
    [hReal : IsMarkovProcessRealization (fun n ↦ Kernel.translate ν.toMeasure ^ n) P X]
    (x : LatticePoint d) :
    greenFunction P X x x = ∑' n : ℕ, (Kernel.translate ν.toMeasure ^ n) 0 {0} := by
  rw [greenFunction_eq_tsum_stateProbabilities P X hReal.measurable_process x x]
  refine tsum_congr fun n ↦ ?_
  change (P x : Measure Ω) (X n ⁻¹' {x}) = (Kernel.translate ν.toMeasure ^ n) 0 {0}
  rw [← Measure.map_apply (hReal.measurable_process n) (measurableSet_singleton x),
    hReal.transition_eq x n, Kernel.translate_pow_apply_self_eq_zero]

/-- A lattice convolution walk has the same diagonal Green value at every starting point. -/
theorem latticeWalk_greenFunction_self_eq_origin
    {Ω : Type u} [MeasurableSpace Ω] {d : ℕ} (ν : PMF (LatticePoint d))
    (P : LatticePoint d → ProbabilityMeasure Ω) (X : ℕ → Ω → LatticePoint d)
    [IsMarkovProcessRealization (fun n ↦ Kernel.translate ν.toMeasure ^ n) P X]
    (x : LatticePoint d) :
    greenFunction P X x x = greenFunction P X 0 0 :=
  (latticeWalk_greenFunction_self_eq_tsum_originMass ν P X x).trans
    (latticeWalk_greenFunction_self_eq_tsum_originMass ν P X 0).symm

/-- A realization of the lattice convolution walk with increment law `ν` is recurrent when
the total return mass at the origin is infinite. -/
theorem latticeWalk_isRecurrent_of_tsum_origin_eq_top
    {Ω : Type u} [MeasurableSpace Ω] {d : ℕ} (ν : PMF (LatticePoint d))
    (P : LatticePoint d → ProbabilityMeasure Ω) (X : ℕ → Ω → LatticePoint d)
    [IsMarkovProcessRealization (fun n ↦ Kernel.translate ν.toMeasure ^ n) P X]
    (hOrigin : (∑' n : ℕ, (Kernel.translate ν.toMeasure ^ n) 0 {0}) = ⊤) :
    IsRecurrentMarkovChain P X := by
  intro x
  apply isRecurrentState_of_tsum_kernel_self_eq_top (fun n ↦ Kernel.translate ν.toMeasure ^ n) P X x
  calc
    (∑' n : ℕ, (Kernel.translate ν.toMeasure ^ n) x {x}) =
        ∑' n : ℕ, (Kernel.translate ν.toMeasure ^ n) 0 {0} := by
      apply tsum_congr
      intro n
      rw [latticeKernelPow_row_eq_translate ν n x, ← Kernel.translate_apply,
        Kernel.translate_apply_singleton, sub_self]
    _ = ⊤ := hOrigin

/-- In dimension `D ≥ 3`, a nonrecurrent realization of the powers of the lattice
convolution kernel with step law `ν` is a transient Markov chain for
`latticeConvolutionStepMatrix ν` if the kernel is irreducible with respect to counting measure. -/
theorem latticeWalk_isTransient_of_not_isRecurrent
    {Ω : Type u} [MeasurableSpace Ω] {D : ℕ}
    (_hD : 3 ≤ D)
    (ν : PMF (LatticePoint D))
    (P : LatticePoint D → ProbabilityMeasure Ω) (X : ℕ → Ω → LatticePoint D)
    [IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel (latticeConvolutionStepMatrix ν) ^ n) P X]
    [Kernel.IsIrreducible
      (Measure.count : Measure (LatticePoint D))
      (discreteMatrixKernel (latticeConvolutionStepMatrix ν))]
    (hnotrec : ¬ IsRecurrentMarkovChain P X) :
    IsTransientMarkovChain (latticeConvolutionStepMatrix ν) P X := by
  have htransient :
      ∀ x : LatticePoint D, IsTransientState P X x := by
    rcases
        recurrent_or_transient_of_matrixKernel_irreducible
          (p := latticeConvolutionStepMatrix ν) (P := P) (X := X) with
      hrec | hstates
    · exact False.elim (hnotrec hrec)
    · exact hstates
  exact isTransientMarkovChain_of_forall_isTransientState
    (p := latticeConvolutionStepMatrix ν) (P := P) (X := X) htransient

section

variable (D : ℕ)

private def signedCoordinateStep (D : ℕ) (s : Bool × Fin D) : LatticePoint D :=
  if s.1 then Pi.single s.2 (1 : ℤ) else Pi.single s.2 (-1)

private def signedStepWordSum (D : ℕ) {n : ℕ} (w : Fin n → Bool × Fin D) : LatticePoint D :=
  ∑ j, signedCoordinateStep D (w j)

private lemma latticeMapConv_eq_mapProdSum {D : ℕ} {α : Type*} {β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α → LatticePoint D) (g : β → LatticePoint D)
    (hf : Measurable f) (hg : Measurable g) :
    Measure.map f μ ∗ Measure.map g ν =
      Measure.map (fun s : α × β ↦ f s.1 + g s.2) (μ.prod ν) := by
  rw [Measure.conv]
  rw [Measure.map_prod_map μ ν hf hg]
  have hsumMap :
      ((fun x : LatticePoint D × LatticePoint D ↦ x.1 + x.2) ∘ Prod.map f g) =
        (fun s : α × β ↦ f s.1 + g s.2) := by
    funext s
    cases s
    rfl
  simpa [hsumMap] using
    (Measure.map_map
      (μ := μ.prod ν)
      (g := fun x : LatticePoint D × LatticePoint D ↦ x.1 + x.2)
      (f := Prod.map f g)
      (by fun_prop)
      (by fun_prop))

private lemma symmetricSimpleRandomWalkStepMeasure_eq_signedCoordinateStepMap
    [NeZero D] :
    (symmetricSimpleRandomWalkStepPMF D).toMeasure =
      Measure.map (signedCoordinateStep D) ((PMF.uniformOnFintype (Bool × Fin D)).toMeasure) := by
  change ((PMF.uniformOnFintype (Bool × Fin D)).map (signedCoordinateStep D)).toMeasure = _
  exact (PMF.toMeasure_map (signedCoordinateStep D)
    (PMF.uniformOnFintype (Bool × Fin D)) (measurable_of_countable _)).symm

private lemma uniformSignedWordPi_eq_uniformMeasure (D m : ℕ) [NeZero D] :
    Measure.pi (fun _ : Fin m ↦ ((PMF.uniformOnFintype (Bool × Fin D)).toMeasure)) =
      (PMF.uniformOnFintype (Fin m → Bool × Fin D)).toMeasure := by
  refine Measure.ext_of_singleton ?_
  intro w
  rw [Measure.pi_singleton]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [PMF.uniformOnFintype_apply, ENNReal.inv_pow]

private lemma symmetricSimpleRandomWalkOriginLaw_eq_signedWordPiMap [NeZero D] :
    ∀ m : ℕ,
      ((Kernel.translate (symmetricSimpleRandomWalkStepPMF D).toMeasure ^ m)
        (0 : LatticePoint D)) =
        Measure.map (signedStepWordSum D)
          (Measure.pi fun _ : Fin m ↦ ((PMF.uniformOnFintype (Bool × Fin D)).toMeasure))
  | 0 => by
      let cube0 : Measure (Fin 0 → Bool × Fin D) :=
        Measure.pi fun _ : Fin 0 ↦ ((PMF.uniformOnFintype (Bool × Fin D)).toMeasure)
      have hcube0 :
          cube0 = Measure.dirac (Fin.elim0 : Fin 0 → Bool × Fin D) := by
        refine Measure.ext_of_singleton ?_
        intro w
        have hw : w = (Fin.elim0 : Fin 0 → Bool × Fin D) := by
          funext i
          exact Fin.elim0 i
        subst hw
        rw [Measure.pi_singleton]
        simp
      change Measure.dirac (0 : LatticePoint D) =
        Measure.map (signedStepWordSum D) cube0
      rw [hcube0, Measure.map_dirac]
      simp [signedStepWordSum]
  | n + 1 => by
      let stepMeasure : Measure (Bool × Fin D) :=
        ((PMF.uniformOnFintype (Bool × Fin D)).toMeasure)
      let cube : (m : ℕ) → Measure (Fin m → Bool × Fin D) :=
        fun m ↦ Measure.pi fun _ : Fin m ↦ stepMeasure
      let κ : Kernel (LatticePoint D) (LatticePoint D) :=
        Kernel.translate (symmetricSimpleRandomWalkStepPMF D).toMeasure
      let split :
          MeasurableEquiv (Fin (n + 1) → Bool × Fin D)
            ((Bool × Fin D) × (Fin n → Bool × Fin D)) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool × Fin D) 0
      have hpow : κ ^ (n + 1) = κ ∘ₖ (κ ^ n) := by
        simpa [pow_one, Nat.one_add] using (ProbabilityTheory.Kernel.pow_add κ 1 n)
      have hsplit :
          (cube (n + 1)).map split = stepMeasure.prod (cube n) := by
        exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ stepMeasure) 0).map_eq
      calc
        (κ ^ (n + 1)) (0 : LatticePoint D) = κ ∘ₘ ((κ ^ n) (0 : LatticePoint D)) := by
          rw [hpow, Kernel.comp_apply]
        _ = ((κ ^ n) (0 : LatticePoint D)) ∗ (symmetricSimpleRandomWalkStepPMF D).toMeasure := by
          exact Kernel.translate_comp_measure _ _
        _ = Measure.map (signedStepWordSum D) (cube n) ∗
              Measure.map (signedCoordinateStep D) stepMeasure := by
              rw [symmetricSimpleRandomWalkOriginLaw_eq_signedWordPiMap n,
                symmetricSimpleRandomWalkStepMeasure_eq_signedCoordinateStepMap (D := D)]
        _ = Measure.map (signedCoordinateStep D) stepMeasure ∗
              Measure.map (signedStepWordSum D) (cube n) := by
              rw [Measure.conv_comm]
        _ = Measure.map
              (fun s : (Bool × Fin D) × (Fin n → Bool × Fin D) ↦
                signedCoordinateStep D s.1 + signedStepWordSum D s.2)
              (stepMeasure.prod (cube n)) := by
              exact latticeMapConv_eq_mapProdSum
                (D := D)
                (μ := stepMeasure)
                (ν := cube n)
                (f := signedCoordinateStep D)
                (g := signedStepWordSum D)
                (measurable_of_countable _)
                (measurable_of_countable _)
        _ = Measure.map
              (fun s : (Bool × Fin D) × (Fin n → Bool × Fin D) ↦
                signedCoordinateStep D s.1 + signedStepWordSum D s.2)
              ((cube (n + 1)).map split) := by
              rw [hsplit]
        _ = Measure.map
              ((fun s : (Bool × Fin D) × (Fin n → Bool × Fin D) ↦
                  signedCoordinateStep D s.1 + signedStepWordSum D s.2) ∘ split)
              (cube (n + 1)) := by
              rw [Measure.map_map (by fun_prop) split.measurable]
        _ = Measure.map (signedStepWordSum D) (cube (n + 1)) := by
              congr 1
              funext w
              simpa [split, signedStepWordSum, Fin.tail] using
                (Fin.sum_univ_succAbove
                  (f := fun j : Fin (n + 1) ↦ signedCoordinateStep D (w j))
                  0).symm

private lemma symmetricSimpleRandomWalkOriginLaw_eq_signedWordUniformMeasure [NeZero D]
    (m : ℕ) :
    ((Kernel.translate (symmetricSimpleRandomWalkStepPMF D).toMeasure ^ m)
      (0 : LatticePoint D)) =
      Measure.map (signedStepWordSum D)
        ((PMF.uniformOnFintype (Fin m → Bool × Fin D)).toMeasure) := by
  rw [symmetricSimpleRandomWalkOriginLaw_eq_signedWordPiMap D m]
  congr 1
  exact uniformSignedWordPi_eq_uniformMeasure D m

end

private def planarStepSigns : Bool × Fin 2 ≃ Bool × Bool where
  toFun s := (s.1, if s.2 = 0 then s.1 else !s.1)
  invFun s := (s.1, if s.1 = s.2 then 0 else 1)
  left_inv := by
    rintro ⟨b, i⟩
    fin_cases i <;> cases b <;> decide
  right_inv := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> decide

private def planarWordSigns (m : ℕ) :
    (Fin m → Bool × Fin 2) ≃ (Fin m → Bool) × (Fin m → Bool) :=
  (Equiv.piCongrRight fun _ : Fin m ↦ planarStepSigns).trans
    (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ ↦ Bool) (fun _ ↦ Bool))

private def stepSign (b : Bool) : ℤ := if b then 1 else -1

private theorem planarStepSigns_coord (s : Bool × Fin 2) :
    stepSign (planarStepSigns s).1 = signedCoordinateStep 2 s 0 + signedCoordinateStep 2 s 1 ∧
    stepSign (planarStepSigns s).2 = signedCoordinateStep 2 s 0 - signedCoordinateStep 2 s 1 := by
  obtain ⟨b, i⟩ := s
  fin_cases i <;> cases b <;> decide

private theorem planarWordSum_eq_zero_iff {m : ℕ} (w : Fin m → Bool × Fin 2) :
    signedStepWordSum 2 w = 0 ↔
      (∑ i, stepSign ((planarWordSigns m w).1 i)) = 0 ∧
      (∑ i, stepSign ((planarWordSigns m w).2 i)) = 0 := by
  let a := ∑ i, signedCoordinateStep 2 (w i) 0
  let b := ∑ i, signedCoordinateStep 2 (w i) 1
  have h₀ : signedStepWordSum 2 w 0 = a := by simp [signedStepWordSum, a]
  have h₁ : signedStepWordSum 2 w 1 = b := by simp [signedStepWordSum, b]
  have hPlus : (∑ i, stepSign ((planarWordSigns m w).1 i)) = a + b := by
    change (∑ i, stepSign (planarStepSigns (w i)).1) = a + b
    simp only [(planarStepSigns_coord _).1, Finset.sum_add_distrib, a, b]
  have hMinus : (∑ i, stepSign ((planarWordSigns m w).2 i)) = a - b := by
    change (∑ i, stepSign (planarStepSigns (w i)).2) = a - b
    simp only [(planarStepSigns_coord _).2, Finset.sum_sub_distrib, a, b]
  rw [hPlus, hMinus]
  constructor
  · intro heq
    have ha : a = 0 := h₀.symm.trans (congrFun heq 0)
    have hb : b = 0 := h₁.symm.trans (congrFun heq 1)
    simp [ha, hb]
  · rintro ⟨hadd, hsub⟩
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    funext i
    fin_cases i
    · exact h₀.trans ha
    · exact h₁.trans hb

private theorem planarWordSigns_map (m : ℕ) :
    ((PMF.uniformOnFintype (Fin m → Bool × Fin 2)).toMeasure).map (planarWordSigns m) =
      ((PMF.uniformOnFintype (Fin m → Bool)).toMeasure).prod
        ((PMF.uniformOnFintype (Fin m → Bool)).toMeasure) := by
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    show (planarWordSigns m) ⁻¹' {w} = {(planarWordSigns m).symm w} by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact (Equiv.eq_symm_apply (planarWordSigns m)).symm,
    show ({w} : Set ((Fin m → Bool) × (Fin m → Bool))) = {w.1} ×ˢ {w.2} by simp,
    Measure.prod_prod]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOnFintype_apply]
  rw [Fintype.card_congr (planarWordSigns m), Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]

/-- After `2 * n` steps, the symmetric nearest-neighbor walk on `ℤ²` started at the
origin has real return mass equal to the square of the normalized central binomial coefficient. -/
theorem symmetricSimpleRandomWalk_evenReturnMass_dimTwo (n : ℕ) :
    ((Kernel.translate (symmetricSimpleRandomWalkStepPMF 2).toMeasure ^ (2 * n)) 0 {0}).toReal =
      ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) ^ 2 := by
  let m := 2 * n
  let Z : Set (Fin m → Bool) := {b | ∑ i, stepSign (b i) = 0}
  let μ := (PMF.uniformOnFintype (Fin m → Bool)).toMeasure
  have hPreimage :
      (signedStepWordSum 2 : (Fin m → Bool × Fin 2) → LatticePoint 2) ⁻¹' {0} =
        (planarWordSigns m) ⁻¹' (Z ×ˢ Z) := by
    ext w
    exact planarWordSum_eq_zero_iff w
  have hZ : MeasurableSet Z := (Set.to_countable Z).measurableSet
  have hMass : μ.real Z = (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n := by
    have hEven : Even (2 * n) := ⟨n, by omega⟩
    have hHalf : (2 * n) / 2 = n := by omega
    have hPow : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
    simpa [μ, Z, m, stepSign, pi_uniformBool_eq_uniformOfFintype, hEven, hHalf, hPow] using
      uniformBoolSignSum_zeroMass (2 * n)
  rw [symmetricSimpleRandomWalkOriginLaw_eq_signedWordUniformMeasure 2 m,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hPreimage,
    ← Measure.map_apply (measurable_of_countable (planarWordSigns m)) (hZ.prod hZ),
    planarWordSigns_map, Measure.prod_prod]
  change (μ Z * μ Z).toReal = _
  rw [ENNReal.toReal_mul, ← pow_two]
  change (μ.real Z) ^ 2 = _
  rw [hMass]

private lemma centralBinomialReturnProbability_sq_ge_piInv_div_succ (n : ℕ) :
    1 / (Real.pi * (n + 1 : ℝ)) ≤
      (((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) ^ 2) := by
  have hden_pos :
      0 < (((2 * n + 1 : ℕ) : ℝ) * Real.Wallis.W n) := by
    exact mul_pos (by positivity) (Real.Wallis.W_pos n)
  have hden_le :
      (((2 * n + 1 : ℕ) : ℝ) * Real.Wallis.W n) ≤ Real.pi * (n + 1 : ℝ) := by
    have hhalf_le : (((2 * n + 1 : ℕ) : ℝ) / 2) ≤ (n + 1 : ℝ) := by
      have hnat :
          (((2 * n + 1 : ℕ) : ℝ)) ≤ 2 * (n + 1 : ℝ) := by
        exact_mod_cast (show 2 * n + 1 ≤ 2 * (n + 1) by omega)
      linarith
    calc
      (((2 * n + 1 : ℕ) : ℝ) * Real.Wallis.W n)
          ≤ (((2 * n + 1 : ℕ) : ℝ) * (Real.pi / 2)) := by
            gcongr
            exact Real.Wallis.W_le n
      _ ≤ Real.pi * (n + 1 : ℝ) := by
            nlinarith [hhalf_le, Real.pi_pos]
  calc
    1 / (Real.pi * (n + 1 : ℝ))
      ≤ 1 / ((((2 * n + 1 : ℕ) : ℝ) * Real.Wallis.W n)) := by
          exact one_div_le_one_div_of_le hden_pos hden_le
    _ = (((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) ^ 2) := by
          rw [Real.centralBinom_div_four_pow_sq_eq_wallis]

/-- Every realization of the symmetric nearest-neighbor random walk on `ℤ²` with step
law `symmetricSimpleRandomWalkStepPMF 2` returns to its starting point almost surely
at a strictly positive time. -/
theorem symmetricSimpleRandomWalk_isRecurrent_dimTwo
    {Ω : Type u} [MeasurableSpace Ω]
    (P : LatticePoint 2 → ProbabilityMeasure Ω) (X : ℕ → Ω → LatticePoint 2)
    [IsMarkovProcessRealization
      (fun n ↦ Kernel.translate (symmetricSimpleRandomWalkStepPMF 2).toMeasure ^ n) P X] :
    IsRecurrentMarkovChain P X := by
  apply latticeWalk_isRecurrent_of_tsum_origin_eq_top (symmetricSimpleRandomWalkStepPMF 2) P X
  let a (k : ℕ) : ℝ≥0∞ := (Kernel.translate (symmetricSimpleRandomWalkStepPMF 2).toMeasure ^ k) 0 {0}
  change (∑' k, a k) = ⊤
  have hEven : (∑' n : ℕ, a (2 * n)) = ⊤ := by
    by_contra hFinite
    have hSummable : Summable (fun n : ℕ ↦ (a (2 * n)).toReal) :=
      ENNReal.summable_toReal hFinite
    have hHarmonic : Summable (fun n : ℕ ↦ 1 / (Real.pi * (n + 1 : ℝ))) := by
      refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hSummable
      simpa only [a, symmetricSimpleRandomWalk_evenReturnMass_dimTwo] using
        centralBinomialReturnProbability_sq_ge_piInv_div_succ n
    have hShift : Summable (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) := by
      refine (hHarmonic.mul_left Real.pi).congr fun n ↦ ?_
      field_simp [Real.pi_ne_zero]
    apply Real.not_summable_one_div_natCast
    exact (summable_nat_add_iff 1).1 (by simpa using hShift)
  have hInjective : Function.Injective (fun n : ℕ ↦ 2 * n) := by
    intro i j h
    change 2 * i = 2 * j at h
    omega
  apply top_unique
  rw [← hEven]
  exact ENNReal.tsum_comp_le_tsum_of_injective hInjective a

end ProbabilityTheory
