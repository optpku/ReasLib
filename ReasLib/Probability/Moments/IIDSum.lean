/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Order.Group.Lattice
import ReasLib.Combinatorics.Choose
import ReasLib.Combinatorics.Multinomial.Support

/-!
# Moments of sums of centered independent identically distributed variables

For centered independent identically distributed real variables with all
absolute moments finite, the magnitude of the raw moment of order `2k - 1` of
a sum of `n` terms is bounded by a constant times `n^(k - 1)` for `k ≥ 1`.
In the even moment of order `2k`, the pairings give the leading term
`(2k)! / (2^k k!)` times the common second moment to the `k`-th power times
`n^k`. The error is bounded by a constant times `n^(k - 1)`.

Independence factors the mixed moments, and centering eliminates every term
in which an index occurs exactly once.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 15.
-/

public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- The mixed moment attached to a finite word factors through the
coordinate moments indexed by its multiplicities. -/
private theorem tupleMoment_eq_prodIntegrals
    (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    {m n : ℕ} (u : Fin m → Fin n) :
    ∫ ω, ∏ j : Fin m, X (u j) ω ∂P =
      ∏ i : Fin n, ∫ ω, X i ω ^ Fin.wordHistogram u i ∂P := by
  let Xfin : Fin n → Ω → ℝ := fun i ↦ X i
  have hindepFin : iIndepFun Xfin P := hindep.precomp Fin.val_injective
  have hmeas : ∀ i : Fin n, AEMeasurable (Xfin i) P := fun i ↦ (hident i).aemeasurable_fst
  have hpowMeas :
      ∀ i : Fin n,
        AEStronglyMeasurable (fun x : ℝ ↦ x ^ Fin.wordHistogram u i) (P.map (Xfin i)) := by
    intro i
    exact (continuous_pow _).aestronglyMeasurable
  -- Proof comment: rewrite the tuple product as a product over distinct coordinates and then use
  -- independence of the restricted `Fin n` family.
  calc
    ∫ ω, ∏ j : Fin m, X (u j) ω ∂P =
        ∫ ω, ∏ i : Fin n, X i ω ^ Fin.wordHistogram u i ∂P := by
          refine integral_congr_ae ?_
          filter_upwards with ω
          simpa using Fin.prod_comp_eq_prod_pow_wordHistogram u (fun i ↦ X i ω)
    _ = ∏ i : Fin n, ∫ ω, X i ω ^ Fin.wordHistogram u i ∂P := by
          simpa [Xfin] using hindepFin.integral_fun_prod_comp
            (X := Xfin) hmeas hpowMeas

/-- If one coordinate appears exactly once in a tuple word, the
corresponding centered mixed moment vanishes. -/
private theorem tupleMoment_eq_zero_of_tupleMultiplicity_eq_one
    (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (h0 : ∫ ω, X 0 ω ∂P = 0)
    {m n : ℕ} (u : Fin m → Fin n) {i : Fin n}
    (hi : Fin.wordHistogram u i = 1) :
    ∫ ω, ∏ j : Fin m, X (u j) ω ∂P = 0 := by
  have hfactor := tupleMoment_eq_prodIntegrals (X := X) (P := P) hindep hident u
  have hsingle :
      ∫ ω, X i ω ^ Fin.wordHistogram u i ∂P = 0 := by
    -- Proof comment: the singled-out coordinate has first moment `0` by identical distribution.
    calc
      ∫ ω, X i ω ^ Fin.wordHistogram u i ∂P = ∫ ω, X i ω ∂P := by
        simpa [hi]
      _ = ∫ ω, X 0 ω ∂P := by
        simpa using ((hident i).integral_eq)
      _ = 0 := h0
  have hi_mem : i ∈ (Finset.univ : Finset (Fin n)) := by
    simp
  -- Proof comment: once the `i`-factor is zero, the whole finite product is zero.
  calc
    ∫ ω, ∏ j : Fin m, X (u j) ω ∂P
      = ∏ j : Fin n, ∫ ω, X j ω ^ Fin.wordHistogram u j ∂P := hfactor
    _ = 0 := by
          exact Finset.prod_eq_zero_iff.2 ⟨i, hi_mem, hsingle⟩

/-- If no tuple multiplicity is equal to `1`, then at most half of
the tuple length can be occupied by distinct coordinates. -/
private theorem two_mul_card_nonzero_tupleMultiplicity_le
    {m n : ℕ} (u : Fin m → Fin n)
    (h_no_one : ∀ i : Fin n, Fin.wordHistogram u i ≠ 1) :
    2 * (Finset.univ.filter fun i : Fin n ↦ Fin.wordHistogram u i ≠ 0).card ≤ m := by
  exact Fin.two_mul_card_nonzero_profile_le (Fin.wordHistogram u) (Fin.sum_wordHistogram u)
    h_no_one

/-- A profile-indexed mixed moment factors into the product of the
coordinate moments. -/
private theorem profileMoment_eq_prodCoordinateMoments
    (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    {n : ℕ} (a : Fin n → ℕ) :
    ∫ ω, ∏ i : Fin n, X i ω ^ a i ∂P =
      ∏ i : Fin n, ∫ ω, X i ω ^ a i ∂P := by
  let Xfin : Fin n → Ω → ℝ := fun i ↦ X i
  have hindepFin : iIndepFun Xfin P := hindep.precomp Fin.val_injective
  have hmeas : ∀ i : Fin n, AEMeasurable (Xfin i) P := fun i ↦ (hident i).aemeasurable_fst
  have hpowMeas :
      ∀ i : Fin n,
        AEStronglyMeasurable (fun x : ℝ ↦ x ^ a i) (P.map (Xfin i)) := by
    intro i
    exact (continuous_pow _).aestronglyMeasurable
  -- Proof comment: restrict the iid family to `Fin n` and then apply the finite-product integral
  -- factorization from the independence API.
  simpa [Xfin] using hindepFin.integral_fun_prod_comp
    (X := Xfin) hmeas hpowMeas

/-- If a profile has a coordinate with exponent `1`, then the
corresponding mixed moment vanishes because the common mean is `0`. -/
private theorem profileMoment_eq_zero_of_hasExponentOne
    (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (h0 : ∫ ω, X 0 ω ∂P = 0)
    {n : ℕ} (a : Fin n → ℕ) {i : Fin n}
    (hi : a i = 1) :
    ∫ ω, ∏ j : Fin n, X j ω ^ a j ∂P = 0 := by
  have hfactor := profileMoment_eq_prodCoordinateMoments (X := X) (P := P) hindep hident a
  have hsingle : ∫ ω, X i ω ^ a i ∂P = 0 := by
    -- Proof comment: identical distribution transports the centered first moment from `X 0` to
    -- the singled-out coordinate.
    calc
      ∫ ω, X i ω ^ a i ∂P = ∫ ω, X i ω ∂P := by
        simpa [hi]
      _ = ∫ ω, X 0 ω ∂P := by
        simpa using (hident i).integral_eq
      _ = 0 := h0
  have hi_mem : i ∈ (Finset.univ : Finset (Fin n)) := by
    simp
  -- Proof comment: split off the `i`-factor from the product of one-dimensional moments.
  calc
    ∫ ω, ∏ j : Fin n, X j ω ^ a j ∂P = ∏ j : Fin n, ∫ ω, X j ω ^ a j ∂P := hfactor
    _ = 0 := by
          exact Finset.prod_eq_zero_iff.2 ⟨i, hi_mem, hsingle⟩

/-- The mixed moment of a pure pair profile is the `k`th power of the
common second moment. -/
private theorem pairProfileMoment_eq_secondMoment_pow
    (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    {k n : ℕ} {s : Finset (Fin n)}
    (hs : s ∈ (Finset.univ : Finset (Fin n)).powersetCard k) :
    ∫ ω, ∏ i : Fin n, X i ω ^ Fin.pairProfile s i ∂P =
      (∫ ω, X 0 ω ^ 2 ∂P) ^ k := by
  classical
  have hfactor :=
    profileMoment_eq_prodCoordinateMoments (X := X) (P := P) hindep hident (Fin.pairProfile s)
  have hprod_pair :
      ∏ i : Fin n, ∫ ω, X i ω ^ Fin.pairProfile s i ∂P =
        Finset.prod s (fun i ↦ ∫ ω, X i ω ^ 2 ∂P) := by
    -- Proof comment: only the coordinates in `s` contribute nontrivially, and on `s` the
    -- profile exponent is exactly `2`.
    calc
      ∏ i : Fin n, ∫ ω, X i ω ^ Fin.pairProfile s i ∂P
          = ∏ i : Fin n, if i ∈ s then ∫ ω, X i ω ^ 2 ∂P else 1 := by
              refine Finset.prod_congr rfl ?_
              intro i hi
              by_cases hi_mem : i ∈ s
              · simp [Fin.pairProfile, hi_mem]
              · simp [Fin.pairProfile, hi_mem]
      _ = Finset.prod s (fun i ↦ ∫ ω, X i ω ^ 2 ∂P) := by
            simpa using
              (Finset.prod_ite_mem (s := s) (f := fun i : Fin n ↦ ∫ ω, X i ω ^ 2 ∂P))
  have hconst :
      ∀ i ∈ s, ∫ ω, X i ω ^ 2 ∂P = ∫ ω, X 0 ω ^ 2 ∂P := by
    intro i hi
    have hpowIdent : IdentDistrib (fun ω ↦ X i ω ^ 2) (fun ω ↦ X 0 ω ^ 2) P P :=
      (hident i).comp (measurable_id.pow_const 2)
    simpa [Function.comp] using hpowIdent.integral_eq
  -- Proof comment: after factorization, every surviving second moment is the common second
  -- moment, so the support product becomes a `k`th power.
  calc
    ∫ ω, ∏ i : Fin n, X i ω ^ Fin.pairProfile s i ∂P
        = ∏ i : Fin n, ∫ ω, X i ω ^ Fin.pairProfile s i ∂P := hfactor
    _ = Finset.prod s (fun i ↦ ∫ ω, X i ω ^ 2 ∂P) := hprod_pair
    _ = (∫ ω, X 0 ω ^ 2 ∂P) ^ s.card := Finset.prod_eq_pow_card hconst
    _ = (∫ ω, X 0 ω ^ 2 ∂P) ^ k := by rw [(Finset.mem_powersetCard.mp hs).2]

/-- Summing the pure pair profiles over all `k`-subsets produces the
exact leading term in the even moment expansion. -/
private theorem pairProfilesContribution_eq_chooseMainTerm
    (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    {k n : ℕ} :
    ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (Nat.multinomial (Finset.univ : Finset (Fin n)) (Fin.pairProfile s) : ℝ) *
        (∫ ω, ∏ i : Fin n, X i ω ^ Fin.pairProfile s i ∂P)
      = (((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k)) *
          (∫ ω, X 0 ω ^ 2 ∂P) ^ k) * (n.choose k : ℝ) := by
  let A : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hconst :
      ∀ s ∈ A,
        (Nat.multinomial (Finset.univ : Finset (Fin n)) (Fin.pairProfile s) : ℝ) *
            (∫ ω, ∏ i : Fin n, X i ω ^ Fin.pairProfile s i ∂P) =
          ((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k)) *
            (∫ ω, X 0 ω ^ 2 ∂P) ^ k := by
    intro s hsA
    -- Proof comment: every pure pair profile contributes the same exact main-term factor.
    rw [Fin.multinomial_pairProfile hsA,
      pairProfileMoment_eq_secondMoment_pow (X := X) (P := P) hindep hident hsA]
  have hcard : A.card = n.choose k := by
    simpa [A] using (Finset.card_powersetCard k (Finset.univ : Finset (Fin n)))
  have hsum :
      Finset.sum A (fun s ↦
        (Nat.multinomial (Finset.univ : Finset (Fin n)) (Fin.pairProfile s) : ℝ) *
          (∫ ω, ∏ i : Fin n, X i ω ^ Fin.pairProfile s i ∂P)) =
        (((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k)) *
          (∫ ω, X 0 ω ^ 2 ∂P) ^ k) * (n.choose k : ℝ) := by
    calc
      Finset.sum A (fun s ↦
          (Nat.multinomial (Finset.univ : Finset (Fin n)) (Fin.pairProfile s) : ℝ) *
            (∫ ω, ∏ i : Fin n, X i ω ^ Fin.pairProfile s i ∂P))
          = Finset.sum A (fun _s ↦
              (((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k)) *
                (∫ ω, X 0 ω ^ 2 ∂P) ^ k)) := by
                refine Finset.sum_congr rfl ?_
                intro s hs
                exact hconst s hs
      _ = A.card *
            ((((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k)) *
              (∫ ω, X 0 ω ^ 2 ∂P) ^ k)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ = (((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k)) *
            (∫ ω, X 0 ω ^ 2 ∂P) ^ k) * (n.choose k : ℝ) := by
              rw [hcard]
              ring
  simpa [A] using hsum

/-- `degreeMomentEnvelope m` is a finite constant that dominates the
absolute moments of the common law up to degree `m`. -/
private def degreeMomentEnvelope (X : ℕ → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) : ℝ :=
  Finset.sum (Finset.range (m + 1)) fun r ↦ 1 + ∫ ω, |X 0 ω| ^ r ∂P

/-- The degree envelope is nonnegative. -/
private theorem degreeMomentEnvelope_nonneg (m : ℕ) :
    0 ≤ degreeMomentEnvelope (X := X) (P := P) m := by
  -- Proof comment: each summand is `1` plus a nonnegative integral of a nonnegative function.
  refine Finset.sum_nonneg ?_
  intro r hr
  have hint :
      0 ≤ ∫ ω, |X 0 ω| ^ r ∂P := by
    refine integral_nonneg ?_
    intro ω
    positivity
  linarith

/-- The degree envelope is at least `1`, so its powers are monotone
in the exponent. -/
private theorem one_le_degreeMomentEnvelope (m : ℕ) :
    1 ≤ degreeMomentEnvelope (X := X) (P := P) m := by
  have hnonneg :
      ∀ r ∈ Finset.range (m + 1), 0 ≤ 1 + ∫ ω, |X 0 ω| ^ r ∂P := by
    intro r hr
    have hint :
        0 ≤ ∫ ω, |X 0 ω| ^ r ∂P := by
      refine integral_nonneg ?_
      intro ω
      positivity
    linarith
  have hzero :
      1 ≤ 1 + ∫ ω, |X 0 ω| ^ 0 ∂P := by
    have hint :
        0 ≤ ∫ ω, |X 0 ω| ^ 0 ∂P := by
      refine integral_nonneg ?_
      intro ω
      positivity
    linarith
  have hsingle :
      1 + ∫ ω, |X 0 ω| ^ 0 ∂P ≤ degreeMomentEnvelope (X := X) (P := P) m := by
    -- Proof comment: keep the zeroth-degree summand and use nonnegativity on the remaining ones.
    simpa [degreeMomentEnvelope] using
      (Finset.single_le_sum hnonneg (by simp : 0 ∈ Finset.range (m + 1)))
  exact le_trans hzero hsingle

/-- A single coordinate moment of degree at most `m` is bounded by the
degree envelope. -/
private theorem absCoordinateMoment_le_degreeEnvelope
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (h_moments : ∀ k : ℕ, Integrable (fun ω ↦ |X 0 ω| ^ k) P)
    {a m : ℕ} (ha : a ≤ m) (i : ℕ) :
    |∫ ω, X i ω ^ a ∂P| ≤ degreeMomentEnvelope (X := X) (P := P) m := by
  have hAbsIdent :
      IdentDistrib (fun ω ↦ |X i ω| ^ a) (fun ω ↦ |X 0 ω| ^ a) P P := by
    -- Proof comment: push identical distribution through the measurable map
    -- `x ↦ |x| ^ a` so every coordinate has the same absolute `a`th moment.
    simpa only [Function.comp_def] using (hident i).comp (measurable_abs.pow_const a)
  have hAbsi_int : Integrable (fun ω ↦ |X i ω| ^ a) P :=
    (hAbsIdent.integrable_iff).2 (h_moments a)
  have hAbs0_nonneg : 0 ≤ ∫ ω, |X 0 ω| ^ a ∂P := by
    refine integral_nonneg ?_
    intro ω
    positivity
  have hterm_nonneg :
      ∀ r ∈ Finset.range (m + 1), 0 ≤ 1 + ∫ ω, |X 0 ω| ^ r ∂P := by
    intro r hr
    have hnonneg : 0 ≤ ∫ ω, |X 0 ω| ^ r ∂P := by
      refine integral_nonneg ?_
      intro ω
      positivity
    linarith
  have ha_mem : a ∈ Finset.range (m + 1) := by
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ha)
  have hsummand_le :
      1 + ∫ ω, |X 0 ω| ^ a ∂P ≤ degreeMomentEnvelope (X := X) (P := P) m := by
    -- Proof comment: the degree-`a` absolute moment is one summand of the envelope.
    simpa [degreeMomentEnvelope] using
      (Finset.single_le_sum hterm_nonneg ha_mem)
  have hmoment_le :
      ∫ ω, |X 0 ω| ^ a ∂P ≤ degreeMomentEnvelope (X := X) (P := P) m := by
    linarith
  -- Proof comment: bound the mixed moment by the absolute moment, transport it to coordinate `0`,
  -- and then keep that moment inside the finite envelope.
  calc
    |∫ ω, X i ω ^ a ∂P| ≤ ∫ ω, |X i ω ^ a| ∂P := MeasureTheory.abs_integral_le_integral_abs
    _ = ∫ ω, |X i ω| ^ a ∂P := by
          congr 1
          ext ω
          simp [abs_pow]
    _ = ∫ ω, |X 0 ω| ^ a ∂P := by
          simpa using hAbsIdent.integral_eq
    _ ≤ degreeMomentEnvelope (X := X) (P := P) m := hmoment_le

/-- The support of a tuple multiplicity profile has cardinal at most
the tuple length. -/
private theorem card_nonzero_tupleMultiplicity_le {m n : ℕ} (u : Fin m → Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ Fin.wordHistogram u i ≠ 0).card ≤ m := by
  exact Fin.card_nonzero_profile_le (Fin.wordHistogram u) (Fin.sum_wordHistogram u)

/-- Every tuple-word mixed moment of total degree `m` is bounded by
the `m`th power of the degree envelope. -/
private theorem absTupleMoment_le_degreeEnvelope
    (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (h_moments : ∀ k : ℕ, Integrable (fun ω ↦ |X 0 ω| ^ k) P)
    {m n : ℕ} (u : Fin m → Fin n) :
    |∫ ω, ∏ j : Fin m, X (u j) ω ∂P| ≤ degreeMomentEnvelope (X := X) (P := P) m ^ m := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ Fin.wordHistogram u i ≠ 0
  have hfactor := tupleMoment_eq_prodIntegrals (X := X) (P := P) hindep hident u
  have hmult_le (i : Fin n) : Fin.wordHistogram u i ≤ m := by
    calc
      Fin.wordHistogram u i ≤ ∑ j : Fin n, Fin.wordHistogram u j := by
        simpa using
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by simp : i ∈ (Finset.univ : Finset (Fin n))))
      _ = m := Fin.sum_wordHistogram u
  have hsupport_prod :
      (∏ i : Fin n, |∫ ω, X i ω ^ Fin.wordHistogram u i ∂P|) =
        Finset.prod s (fun i ↦ |∫ ω, X i ω ^ Fin.wordHistogram u i ∂P|) := by
    -- Proof comment: coordinates with zero multiplicity contribute the factor `1`, so only the
    -- multiplicity support matters in the product of coordinate moments.
    calc
      ∏ i : Fin n, |∫ ω, X i ω ^ Fin.wordHistogram u i ∂P|
          = ∏ i : Fin n,
              if i ∈ s then |∫ ω, X i ω ^ Fin.wordHistogram u i ∂P| else 1 := by
                refine Finset.prod_congr rfl ?_
                intro i hi
                by_cases hi_mem : i ∈ s
                · simp [hi_mem]
                · have hi0 : Fin.wordHistogram u i = 0 := by
                    by_contra hne
                    exact hi_mem (by simp [s, hne])
                  simp [hi_mem, hi0]
      _ = Finset.prod s (fun i ↦ |∫ ω, X i ω ^ Fin.wordHistogram u i ∂P|) := by
            simpa using
              (Finset.prod_ite_mem
                (s := s) (f := fun i : Fin n ↦ |∫ ω, X i ω ^ Fin.wordHistogram u i ∂P|))
  have hcoord_bound :
      ∀ i ∈ s, |∫ ω, X i ω ^ Fin.wordHistogram u i ∂P| ≤
        degreeMomentEnvelope (X := X) (P := P) m := by
    intro i hi
    exact absCoordinateMoment_le_degreeEnvelope
      (X := X) (P := P) hident h_moments (hmult_le i) i
  have hprod_le :
      Finset.prod s (fun i ↦ |∫ ω, X i ω ^ Fin.wordHistogram u i ∂P|) ≤
        degreeMomentEnvelope (X := X) (P := P) m ^ s.card := by
    let f : Fin n → ℝ := fun i ↦ |∫ ω, X i ω ^ Fin.wordHistogram u i ∂P|
    let E : ℝ := degreeMomentEnvelope (X := X) (P := P) m
    have henv_nonneg : 0 ≤ degreeMomentEnvelope (X := X) (P := P) m :=
      degreeMomentEnvelope_nonneg (X := X) (P := P) m
    -- Proof comment: bound the finite product by induction, using the same envelope bound on each
    -- surviving support factor.
    have hsubset_prod :
        ∀ t : Finset (Fin n), t ⊆ s → Finset.prod t f ≤ E ^ t.card := by
      intro t ht
      induction t using Finset.induction_on with
      | empty =>
          simp [f, E]
      | @insert a t ha ih =>
          have ht_sub : t ⊆ s := by
            intro i hi
            exact ht (by simp [hi, ha])
          have ha_mem : a ∈ s := ht (by simp [ha])
          have hfa_le : f a ≤ E := by
            simpa [f, E] using hcoord_bound a ha_mem
          have hprod_nonneg : 0 ≤ Finset.prod t f := by
            refine Finset.prod_nonneg ?_
            intro i hi
            exact abs_nonneg _
          have hpow_nonneg : 0 ≤ E ^ t.card := by
            exact pow_nonneg henv_nonneg _
          calc
            Finset.prod (insert a t) f = f a * Finset.prod t f := by
              simp [ha]
            _ ≤ E * E ^ t.card := by
                  exact mul_le_mul hfa_le (ih ht_sub) hprod_nonneg henv_nonneg
            _ = E ^ (t.card + 1) := by
                  rw [pow_succ']
            _ = E ^ (insert a t).card := by
                  simp [ha]
    simpa [f, E] using hsubset_prod s (by intro i hi; exact hi)
  have hs_card : s.card ≤ m := by
    simpa [s] using card_nonzero_tupleMultiplicity_le u
  have hpow_mono :
      degreeMomentEnvelope (X := X) (P := P) m ^ s.card ≤
        degreeMomentEnvelope (X := X) (P := P) m ^ m := by
    exact pow_le_pow_right₀ (one_le_degreeMomentEnvelope (X := X) (P := P) m) hs_card
  -- Proof comment: after reducing to the support product, the number of nontrivial factors is at
  -- most `m`, so the whole mixed moment is controlled by the `m`th power of the envelope.
  calc
    |∫ ω, ∏ j : Fin m, X (u j) ω ∂P|
        = Finset.prod s (fun i ↦ |∫ ω, X i ω ^ Fin.wordHistogram u i ∂P|) := by
            rw [hfactor, Finset.abs_prod, hsupport_prod]
    _ ≤ degreeMomentEnvelope (X := X) (P := P) m ^ s.card := hprod_le
    _ ≤ degreeMomentEnvelope (X := X) (P := P) m ^ m := hpow_mono

/-- In odd total degree, a tuple word without singleton
multiplicities has support cardinality at most `k - 1`. -/
private theorem card_nonzero_tupleMultiplicity_le_odd
    {k n : ℕ} (u : Fin (2 * k - 1) → Fin n)
    (hk : 1 ≤ k)
    (h_no_one : ∀ i : Fin n, Fin.wordHistogram u i ≠ 1) :
    (Finset.univ.filter fun i : Fin n ↦ Fin.wordHistogram u i ≠ 0).card ≤ k - 1 := by
  have hhalf := two_mul_card_nonzero_tupleMultiplicity_le u h_no_one
  -- Proof comment: compare the half-support bound with the next even integer `2 * k`.
  omega

/-- A fixed-degree monomial on `Fin n` is dominated by the sum of the
corresponding pure `m`th powers. -/
private theorem monomialAbs_le_sumAbsPow_of_sum_eq
    {m n : ℕ} (hm : 0 < m) (a : Fin n → ℕ) (z : Fin n → ℝ)
    (hsum : ∑ i : Fin n, a i = m) :
    ∏ i : Fin n, |z i| ^ a i ≤ ∑ i : Fin n, |z i| ^ m := by
  have hm0 : (m : ℝ) ≠ 0 := by
    exact_mod_cast hm.ne'
  have hm_pos : (0 : ℝ) < m := by
    exact_mod_cast hm
  have hsum_cast : ∑ i : Fin n, (a i : ℝ) = m := by
    exact_mod_cast hsum
  have hweights_nonneg : ∀ i : Fin n, 0 ≤ (a i : ℝ) / m := by
    intro i
    exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)
  have hweights_sum : ∑ i : Fin n, (a i : ℝ) / m = 1 := by
    calc
      ∑ i : Fin n, (a i : ℝ) / m = (∑ i : Fin n, (a i : ℝ)) / m := by
        rw [Finset.sum_div]
      _ = (m : ℝ) / m := by rw [hsum_cast]
      _ = 1 := by field_simp [hm0]
  have hweights_le_one : ∀ i : Fin n, (a i : ℝ) / m ≤ 1 := by
    intro i
    have hi_le : a i ≤ m := by
      calc
        a i ≤ ∑ j : Fin n, a j := by
          simpa using
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (by simp : i ∈ (Finset.univ : Finset (Fin n))))
        _ = m := hsum
    have hi_cast : (a i : ℝ) ≤ m := by
      exact_mod_cast hi_le
    have hm_inv_nonneg : 0 ≤ (m : ℝ)⁻¹ := by
      positivity
    calc
      (a i : ℝ) / m = (a i : ℝ) * (m : ℝ)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ m * (m : ℝ)⁻¹ := by
            exact mul_le_mul_of_nonneg_right hi_cast hm_inv_nonneg
      _ = 1 := by
            field_simp [hm0]
  have hgeom :=
    Real.geom_mean_le_arith_mean_weighted
      (s := (Finset.univ : Finset (Fin n)))
      (w := fun i : Fin n ↦ (a i : ℝ) / m)
      (z := fun i : Fin n ↦ |z i| ^ m)
      (fun i _ ↦ hweights_nonneg i)
      hweights_sum
      (fun i _ ↦ by positivity)
  have hleft :
      ∏ i : Fin n, (|z i| ^ m) ^ ((a i : ℝ) / m) = ∏ i : Fin n, |z i| ^ a i := by
    refine Finset.prod_congr rfl ?_
    intro i hi
    calc
      (|z i| ^ m) ^ ((a i : ℝ) / m) = |z i| ^ ((m : ℝ) * ((a i : ℝ) / m)) := by
        rw [← Real.rpow_natCast_mul (abs_nonneg (z i)) m ((a i : ℝ) / m)]
      _ = |z i| ^ (a i : ℝ) := by
        congr 2
        field_simp [hm0]
      _ = |z i| ^ a i := by
        rw [Real.rpow_natCast]
  have hright :
      ∑ i : Fin n, ((a i : ℝ) / m) * |z i| ^ m ≤ ∑ i : Fin n, |z i| ^ m := by
    calc
      ∑ i : Fin n, ((a i : ℝ) / m) * |z i| ^ m
          ≤ ∑ i : Fin n, 1 * |z i| ^ m := by
              refine Finset.sum_le_sum ?_
              intro i hi
              exact mul_le_mul_of_nonneg_right (hweights_le_one i) (by positivity)
      _ = ∑ i : Fin n, |z i| ^ m := by simp
  -- Proof comment: apply weighted AM-GM with weights `a i / m`, then drop the weights on the
  -- arithmetic-mean side because each weight is at most `1`.
  calc
    ∏ i : Fin n, |z i| ^ a i = ∏ i : Fin n, (|z i| ^ m) ^ ((a i : ℝ) / m) := hleft.symm
    _ ≤ ∑ i : Fin n, ((a i : ℝ) / m) * |z i| ^ m := hgeom
    _ ≤ ∑ i : Fin n, |z i| ^ m := hright

/-- A tuple-word product of positive length is integrable once the
common absolute moment of the same degree is integrable. -/
private theorem integrable_tupleWordProduct_of_positive
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (h_moments : ∀ k : ℕ, Integrable (fun ω ↦ |X 0 ω| ^ k) P)
    {m n : ℕ} (hm : 0 < m) (u : Fin m → Fin n) :
    Integrable (fun ω ↦ ∏ j : Fin m, X (u j) ω) P := by
  have hcoord_int : ∀ i : Fin n, Integrable (fun ω ↦ |X i ω| ^ m) P := by
    intro i
    have hAbsIdent :
        IdentDistrib (fun ω ↦ |X i ω| ^ m) (fun ω ↦ |X 0 ω| ^ m) P P := by
      -- Proof comment: transport the common `m`th absolute moment to each coordinate by pushing
      -- identical distribution through `x ↦ |x| ^ m`.
      simpa only [Function.comp_def] using (hident i).comp (measurable_abs.pow_const m)
    exact (hAbsIdent.integrable_iff).2 (h_moments m)
  have hsum_int : Integrable (fun ω ↦ ∑ i : Fin n, |X i ω| ^ m) P := by
    -- Proof comment: the dominating sum has finitely many summands, each with the common
    -- integrable `m`th absolute moment.
    exact MeasureTheory.integrable_finset_sum _ fun i _ ↦ hcoord_int i
  have hprod_meas :
      AEStronglyMeasurable (fun ω ↦ ∏ j : Fin m, X (u j) ω) P := by
    -- Proof comment: finite products of a.e.-strongly measurable coordinates are again
    -- a.e.-strongly measurable.
    simpa using
      (Finset.aestronglyMeasurable_fun_prod (s := (Finset.univ : Finset (Fin m))) fun j _ ↦
        ((hident (u j)).aemeasurable_fst.aestronglyMeasurable))
  refine Integrable.mono' hsum_int hprod_meas ?_
  filter_upwards with ω
  -- Proof comment: rewrite the tuple product by multiplicities and then apply the monomial
  -- domination lemma at total degree `m`.
  calc
    ‖∏ j : Fin m, X (u j) ω‖ = ∏ j : Fin m, |X (u j) ω| := by
      rw [Real.norm_eq_abs, Finset.abs_prod]
    _ = ∏ i : Fin n, |X i ω| ^ Fin.wordHistogram u i := by
      simpa using Fin.prod_comp_eq_prod_pow_wordHistogram u (fun i ↦ |X i ω|)
    _ ≤ ∑ i : Fin n, |X i ω| ^ m := by
      exact monomialAbs_le_sumAbsPow_of_sum_eq hm (Fin.wordHistogram u) (fun i ↦ X i ω)
        (Fin.sum_wordHistogram u)

/-- For centered iid real variables with finite absolute moments of every order, the
absolute raw moment of order `2k - 1` of the sum of the first `n` variables is
bounded by a degree-dependent constant times `n^(k - 1)` for `k ≥ 1`. -/
theorem exists_odd_moment_bounds_of_iid_centered
    (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (h0 : ∫ ω, X 0 ω ∂P = 0)
    (h_moments : ∀ k : ℕ, Integrable (fun ω ↦ |X 0 ω| ^ k) P) :
    ∃ d : ℕ → ℝ,
      ∀ k n : ℕ,
        1 ≤ k →
          |∫ ω, (Finset.sum (Finset.range n) (fun i ↦ X i ω)) ^ (2 * k - 1) ∂P| ≤
            d (2 * k - 1) * (n : ℝ) ^ (k - 1) := by
  classical
  let d : ℕ → ℝ := fun m ↦
    if hm : 0 < m then
      let C : ℕ := Classical.choose (Fin.card_words_support_le_bound (m := m) (r := m / 2) hm)
      (C : ℝ) * degreeMomentEnvelope (X := X) (P := P) m ^ m
    else 0
  refine ⟨d, ?_⟩
  intro k n hk
  let m : ℕ := 2 * k - 1
  have hm : 0 < m := by
    dsimp [m]
    omega
  let E : ℝ := degreeMomentEnvelope (X := X) (P := P) m ^ m
  let p : (Fin m → Fin n) → Prop := fun u ↦
    (Finset.univ.filter fun i : Fin n ↦ Fin.wordHistogram u i ≠ 0).card ≤ k - 1
  let C : ℕ := Classical.choose (Fin.card_words_support_le_bound (m := m) (r := m / 2) hm)
  have hE_nonneg : 0 ≤ E := by
    dsimp [E]
    exact pow_nonneg (degreeMomentEnvelope_nonneg (X := X) (P := P) m) m
  have hCbound_nat :
      (((Finset.univ : Finset (Fin m → Fin n)).filter p).card ≤ C * n ^ (k - 1)) := by
    have hchosen :=
      Classical.choose_spec (Fin.card_words_support_le_bound (m := m) (r := m / 2) hm) n
    have hhalf : m / 2 = k - 1 := by
      dsimp [m]
      omega
    simpa [C, p, hhalf] using hchosen
  have hCbound :
      ((((Finset.univ : Finset (Fin m → Fin n)).filter p).card : ℕ) : ℝ) ≤
        (C : ℝ) * (n : ℝ) ^ (k - 1) := by
    exact_mod_cast hCbound_nat
  have hterm_bound (u : Fin m → Fin n) :
      |∫ ω, ∏ j : Fin m, X (u j) ω ∂P| ≤ if p u then E else 0 := by
    by_cases hu : p u
    · -- Proof comment: on the small-support region, the uniform degree-envelope bound closes the
      -- mixed moment directly.
      simpa [E, p, hu] using
        (absTupleMoment_le_degreeEnvelope
          (X := X) (P := P) hindep hident h_moments (u := u))
    · have hexists_one : ∃ i : Fin n, Fin.wordHistogram u i = 1 := by
        by_contra hno
        have h_no_one : ∀ i : Fin n, Fin.wordHistogram u i ≠ 1 := by
          intro i hi
          exact hno ⟨i, hi⟩
        have hsupp : p u := by
          dsimp [p]
          simpa [m] using
            (card_nonzero_tupleMultiplicity_le_odd (u := u) (n := n) hk h_no_one)
        exact hu hsupp
      rcases hexists_one with ⟨i, hi⟩
      have hzero :
          ∫ ω, ∏ j : Fin m, X (u j) ω ∂P = 0 := by
        -- Proof comment: a singleton multiplicity forces a centered first moment factor, so the
        -- whole mixed moment vanishes.
        exact tupleMoment_eq_zero_of_tupleMultiplicity_eq_one
          (X := X) (P := P) hindep hident h0 u hi
      simp [E, hu, hzero, hE_nonneg]
  have hintegrable :
      ∀ u ∈ (Finset.univ : Finset (Fin m → Fin n)),
        Integrable (fun ω ↦ ∏ j : Fin m, X (u j) ω) P := by
    intro u hu
    exact integrable_tupleWordProduct_of_positive
      (X := X) (P := P) hident h_moments hm u
  have hmain :
      |∫ ω, (Finset.sum (Finset.range n) (fun i ↦ X i ω)) ^ m ∂P| ≤
        d m * (n : ℝ) ^ (k - 1) := by
    -- Proof comment: expand the odd power over tuple words, discard the singleton terms, and
    -- count the surviving small-support configurations.
    calc
      |∫ ω, (Finset.sum (Finset.range n) (fun i ↦ X i ω)) ^ m ∂P|
          = |∑ u : Fin m → Fin n, ∫ ω, ∏ j : Fin m, X (u j) ω ∂P| := by
              congr 1
              calc
                ∫ ω, (Finset.sum (Finset.range n) (fun i ↦ X i ω)) ^ m ∂P
                    = ∫ ω, ∑ u : Fin m → Fin n, ∏ j : Fin m, X (u j) ω ∂P := by
                        refine integral_congr_ae <| Filter.Eventually.of_forall fun ω ↦ ?_
                        have hreindex :
                            (∑ i ∈ Finset.range n, X i ω) = ∑ i : Fin n, X i ω :=
                          (Fin.sum_univ_eq_sum_range (f := fun i : ℕ ↦ X i ω) n).symm
                        simpa [hreindex] using
                          (Finset.sum_pow' (s := (Finset.univ : Finset (Fin n)))
                            (f := fun i ↦ X i ω) m)
                _ = ∑ u : Fin m → Fin n, ∫ ω, ∏ j : Fin m, X (u j) ω ∂P := by
                      simpa using
                        (MeasureTheory.integral_finset_sum
                          (μ := P)
                          (s := (Finset.univ : Finset (Fin m → Fin n)))
                          (f := fun u ω ↦ ∏ j : Fin m, X (u j) ω)
                          hintegrable)
      _ ≤ ∑ u : Fin m → Fin n, |∫ ω, ∏ j : Fin m, X (u j) ω ∂P| := by
            simpa using
              (Finset.abs_sum_le_sum_abs
                (s := (Finset.univ : Finset (Fin m → Fin n)))
                (f := fun u ↦ ∫ ω, ∏ j : Fin m, X (u j) ω ∂P))
      _ ≤ ∑ u : Fin m → Fin n, if p u then E else 0 := by
            refine Finset.sum_le_sum ?_
            intro u hu
            exact hterm_bound u
      _ = ((((Finset.univ : Finset (Fin m → Fin n)).filter p).card : ℕ) : ℝ) * E := by
            rw [← Finset.sum_filter]
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((C : ℝ) * (n : ℝ) ^ (k - 1)) * E := by
            gcongr
      _ = d m * (n : ℝ) ^ (k - 1) := by
            rw [show d m = (C : ℝ) * E by simp [d, C, E, hm]]
            ring
  simpa [m] using hmain

/-- A profile-indexed product of positive total degree is integrable
once the common absolute moment of the same degree is integrable. -/
private theorem integrable_profileProduct_of_positive
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (h_moments : ∀ k : ℕ, Integrable (fun ω ↦ |X 0 ω| ^ k) P)
    {m n : ℕ} (hm : 0 < m) (a : Fin n → ℕ)
    (ha : a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) m) :
    Integrable (fun ω ↦ ∏ i : Fin n, X i ω ^ a i) P := by
  have hsum : ∑ i : Fin n, a i = m := (Finset.mem_piAntidiag.mp ha).1
  have hcoord_int : ∀ i : Fin n, Integrable (fun ω ↦ |X i ω| ^ m) P := by
    intro i
    have hAbsIdent :
        IdentDistrib (fun ω ↦ |X i ω| ^ m) (fun ω ↦ |X 0 ω| ^ m) P P := by
      -- Proof comment: the common absolute `m`th moment transfers to every coordinate.
      simpa only [Function.comp_def] using (hident i).comp (measurable_abs.pow_const m)
    exact (hAbsIdent.integrable_iff).2 (h_moments m)
  have hsum_int : Integrable (fun ω ↦ ∑ i : Fin n, |X i ω| ^ m) P := by
    -- Proof comment: finite sums preserve integrability once each coordinate term is integrable.
    exact MeasureTheory.integrable_finset_sum _ fun i _ ↦ hcoord_int i
  have hprod_meas :
      AEStronglyMeasurable (fun ω ↦ ∏ i : Fin n, X i ω ^ a i) P := by
    -- Proof comment: each powered coordinate is a.e.-strongly measurable, so their finite
    -- product is as well.
    simpa using
      (Finset.aestronglyMeasurable_fun_prod (s := (Finset.univ : Finset (Fin n))) fun i _ ↦
        (((hident i).aemeasurable_fst.pow_const (a i)).aestronglyMeasurable))
  refine Integrable.mono' hsum_int hprod_meas ?_
  filter_upwards with ω
  -- Proof comment: after taking absolute values, the profile monomial is controlled by the same
  -- degree-`m` power sum as in the tuple-word case.
  calc
    ‖∏ i : Fin n, X i ω ^ a i‖ = ∏ i : Fin n, |X i ω| ^ a i := by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      refine Finset.prod_congr rfl ?_
      intro i hi
      rw [abs_pow]
    _ ≤ ∑ i : Fin n, |X i ω| ^ m := by
      exact monomialAbs_le_sumAbsPow_of_sum_eq hm a (fun i ↦ X i ω) hsum

/-- Every profile-indexed mixed moment of total degree `m` is
bounded by the `m`th power of the degree envelope. -/
private theorem absProfileMoment_le_degreeEnvelope
    (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (h_moments : ∀ k : ℕ, Integrable (fun ω ↦ |X 0 ω| ^ k) P)
    {m n : ℕ} (a : Fin n → ℕ)
    (ha : a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) m) :
    |∫ ω, ∏ i : Fin n, X i ω ^ a i ∂P| ≤ degreeMomentEnvelope (X := X) (P := P) m ^ m := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a i ≠ 0
  have hsum : ∑ i : Fin n, a i = m := (Finset.mem_piAntidiag.mp ha).1
  have hfactor := profileMoment_eq_prodCoordinateMoments (X := X) (P := P) hindep hident a
  have hmult_le (i : Fin n) : a i ≤ m := by
    calc
      a i ≤ ∑ j : Fin n, a j := by
        simpa using
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (by simp : i ∈ (Finset.univ : Finset (Fin n))))
      _ = m := hsum
  have hsupport_prod :
      (∏ i : Fin n, |∫ ω, X i ω ^ a i ∂P|) =
        Finset.prod s (fun i ↦ |∫ ω, X i ω ^ a i ∂P|) := by
    -- Proof comment: only the nonzero support contributes, since coordinates with exponent `0`
    -- contribute the trivial factor `1`.
    calc
      ∏ i : Fin n, |∫ ω, X i ω ^ a i ∂P|
          = ∏ i : Fin n, if i ∈ s then |∫ ω, X i ω ^ a i ∂P| else 1 := by
              refine Finset.prod_congr rfl ?_
              intro i hi
              by_cases hi_mem : i ∈ s
              · simp [hi_mem]
              · have hi0 : a i = 0 := by
                  by_contra hne
                  exact hi_mem (by simp [s, hne])
                simp [hi_mem, hi0]
      _ = Finset.prod s (fun i ↦ |∫ ω, X i ω ^ a i ∂P|) := by
            simpa using
              (Finset.prod_ite_mem (s := s) (f := fun i : Fin n ↦ |∫ ω, X i ω ^ a i ∂P|))
  have hcoord_bound :
      ∀ i ∈ s, |∫ ω, X i ω ^ a i ∂P| ≤ degreeMomentEnvelope (X := X) (P := P) m := by
    intro i hi
    exact absCoordinateMoment_le_degreeEnvelope
      (X := X) (P := P) hident h_moments (hmult_le i) i
  have hprod_le :
      Finset.prod s (fun i ↦ |∫ ω, X i ω ^ a i ∂P|) ≤
        degreeMomentEnvelope (X := X) (P := P) m ^ s.card := by
    let f : Fin n → ℝ := fun i ↦ |∫ ω, X i ω ^ a i ∂P|
    let E : ℝ := degreeMomentEnvelope (X := X) (P := P) m
    have henv_nonneg : 0 ≤ degreeMomentEnvelope (X := X) (P := P) m :=
      degreeMomentEnvelope_nonneg (X := X) (P := P) m
    -- Proof comment: bound the support product by induction, replacing each factor with the same
    -- degree envelope bound.
    have hsubset_prod :
        ∀ t : Finset (Fin n), t ⊆ s → Finset.prod t f ≤ E ^ t.card := by
      intro t ht
      induction t using Finset.induction_on with
      | empty =>
          simp [f, E]
      | @insert b t hb ih =>
          have ht_sub : t ⊆ s := by
            intro i hi
            exact ht (by simp [hi, hb])
          have hb_mem : b ∈ s := ht (by simp [hb])
          have hfb_le : f b ≤ E := by
            simpa [f, E] using hcoord_bound b hb_mem
          have hprod_nonneg : 0 ≤ Finset.prod t f := by
            refine Finset.prod_nonneg ?_
            intro i hi
            exact abs_nonneg _
          calc
            Finset.prod (insert b t) f = f b * Finset.prod t f := by
              simp [hb]
            _ ≤ E * E ^ t.card := by
                  exact mul_le_mul hfb_le (ih ht_sub) hprod_nonneg henv_nonneg
            _ = E ^ (t.card + 1) := by rw [pow_succ']
            _ = E ^ (insert b t).card := by simp [hb]
    simpa [f, E] using hsubset_prod s (by intro i hi; exact hi)
  have hs_card : s.card ≤ m := by
    simpa [s] using Fin.card_nonzero_profile_le a hsum
  have hpow_mono :
      degreeMomentEnvelope (X := X) (P := P) m ^ s.card ≤
        degreeMomentEnvelope (X := X) (P := P) m ^ m := by
    exact pow_le_pow_right₀ (one_le_degreeMomentEnvelope (X := X) (P := P) m) hs_card
  -- Proof comment: factor the mixed moment into one-dimensional moments, throw away the trivial
  -- zero-exponent factors, and bound each remaining coordinate moment by the common envelope.
  calc
    |∫ ω, ∏ i : Fin n, X i ω ^ a i ∂P|
        = Finset.prod s (fun i ↦ |∫ ω, X i ω ^ a i ∂P|) := by
            rw [hfactor, Finset.abs_prod, hsupport_prod]
    _ ≤ degreeMomentEnvelope (X := X) (P := P) m ^ s.card := hprod_le
    _ ≤ degreeMomentEnvelope (X := X) (P := P) m ^ m := hpow_mono

/-- For centered iid real variables with finite absolute moments of every order, the
moment of order `2k` of the sum of the first `n` variables has leading term
`(2k)! / (2^k k!)` times the common second moment to power `k` times `n^k`.
For `k ≥ 1`, the error is bounded by a degree-dependent constant times `n^(k - 1)`. -/
theorem exists_even_moment_expansion_bounds_of_iid_centered
    (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (h0 : ∫ ω, X 0 ω ∂P = 0)
    (h_moments : ∀ k : ℕ, Integrable (fun ω ↦ |X 0 ω| ^ k) P) :
    ∃ d : ℕ → ℝ,
      ∀ k n : ℕ,
        1 ≤ k →
          |∫ ω, (Finset.sum (Finset.range n) (fun i ↦ X i ω)) ^ (2 * k) ∂P -
              (((Nat.factorial (2 * k) : ℝ) / (((2 : ℝ) ^ k) * (Nat.factorial k : ℝ))) *
                (∫ ω, X 0 ω ^ 2 ∂P) ^ k * (n : ℝ) ^ k)| ≤
            d (2 * k) * (n : ℝ) ^ (k - 1) := by
  classical
  let D : ℕ → ℝ := fun k ↦
    if hk : 1 ≤ k then
      let hm : 0 < 2 * k := by omega
      let Csmall : ℕ :=
        Classical.choose (Fin.card_piAntidiag_support_le_bound (m := 2 * k) (r := k - 1) hm)
      let Cchoose : ℝ := Classical.choose (Nat.choose_sub_pow_div_factorial_bound (k := k) hk)
      let E : ℝ :=
        (Nat.factorial (2 * k) : ℝ) *
          degreeMomentEnvelope (X := X) (P := P) (2 * k) ^ (2 * k)
      let Acoeff : ℝ :=
        ((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k)) * (∫ ω, X 0 ω ^ 2 ∂P) ^ k
      ((Csmall : ℝ) * E) + Acoeff * Cchoose
    else 0
  let d : ℕ → ℝ := fun m ↦ if Even m then D (m / 2) else 0
  refine ⟨d, ?_⟩
  intro k n hk
  let m : ℕ := 2 * k
  let A : Finset (Fin n → ℕ) := Finset.piAntidiag (Finset.univ : Finset (Fin n)) m
  let supp : (Fin n → ℕ) → Finset (Fin n) := fun a ↦ Finset.univ.filter fun i : Fin n ↦ a i ≠ 0
  let noOne : (Fin n → ℕ) → Prop := fun a ↦ ¬ ∃ i : Fin n, a i = 1
  let pairBlock : Finset (Fin n → ℕ) :=
    (A.filter noOne).filter fun a ↦ (supp a).card = k
  let remainderBlock : Finset (Fin n → ℕ) :=
    (A.filter noOne).filter fun a ↦ (supp a).card ≠ k
  let smallBlock : Finset (Fin n → ℕ) :=
    A.filter fun a ↦ (supp a).card ≤ k - 1
  let summand : (Fin n → ℕ) → ℝ := fun a ↦
    (Nat.multinomial (Finset.univ : Finset (Fin n)) a : ℝ) *
      (∫ ω, ∏ i : Fin n, X i ω ^ a i ∂P)
  let Csmall : ℕ :=
    Classical.choose (Fin.card_piAntidiag_support_le_bound (m := m) (r := k - 1) (by
      dsimp [m]
      omega))
  let Cchoose : ℝ := Classical.choose (Nat.choose_sub_pow_div_factorial_bound (k := k) hk)
  let E : ℝ :=
    (Nat.factorial m : ℝ) * degreeMomentEnvelope (X := X) (P := P) m ^ m
  let Acoeff : ℝ :=
    ((Nat.factorial m : ℝ) / ((2 : ℝ) ^ k)) * (∫ ω, X 0 ω ^ 2 ∂P) ^ k
  let targetTerm : ℝ :=
    (((Nat.factorial m : ℝ) / (((2 : ℝ) ^ k) * (Nat.factorial k : ℝ))) *
      (∫ ω, X 0 ω ^ 2 ∂P) ^ k * (n : ℝ) ^ k)
  have hm : 0 < m := by
    dsimp [m]
    omega
  have hDk : D k = ((Csmall : ℝ) * E) + Acoeff * Cchoose := by
    simp [D, hk, Csmall, Cchoose, E, Acoeff, m]
  have hd_eval : d (2 * k) = ((Csmall : ℝ) * E) + Acoeff * Cchoose := by
    have hEven : Even (2 * k) := by
      refine ⟨k, ?_⟩
      omega
    have hdiv : (2 * k) / 2 = k := by
      omega
    simp [d, hEven, hdiv, hDk]
  have hE_nonneg : 0 ≤ E := by
    dsimp [E]
    exact mul_nonneg (by positivity)
      (pow_nonneg (degreeMomentEnvelope_nonneg (X := X) (P := P) m) _)
  have hCchoose_nonneg : 0 ≤ Cchoose := by
    exact (Classical.choose_spec (Nat.choose_sub_pow_div_factorial_bound (k := k) hk)).1
  have hchooseBound :
      ∀ n : ℕ,
        |(n.choose k : ℝ) - (n : ℝ) ^ k / (Nat.factorial k : ℝ)| ≤
          Cchoose * (n : ℝ) ^ (k - 1) := by
    intro n
    exact (Classical.choose_spec (Nat.choose_sub_pow_div_factorial_bound (k := k) hk)).2 n
  have hsecond_nonneg : 0 ≤ ∫ ω, X 0 ω ^ 2 ∂P := by
    refine integral_nonneg ?_
    intro ω
    positivity
  have hAcoeff_nonneg : 0 ≤ Acoeff := by
    dsimp [Acoeff]
    exact mul_nonneg (by positivity) (pow_nonneg hsecond_nonneg _)
  have hprofileIntegrable :
      ∀ a ∈ A, Integrable (fun ω ↦ ∏ i : Fin n, X i ω ^ a i) P := by
    intro a ha
    exact integrable_profileProduct_of_positive
      (X := X) (P := P) hident h_moments hm a (by simpa [A] using ha)
  have hexpand :
      ∫ ω, (Finset.sum (Finset.range n) (fun i ↦ X i ω)) ^ m ∂P = Finset.sum A summand := by
    -- Proof comment: expand the even power over `piAntidiag` profiles and exchange the finite sum
    -- with the integral once all profile monomials are known to be integrable.
    calc
      ∫ ω, (Finset.sum (Finset.range n) (fun i ↦ X i ω)) ^ m ∂P
          = ∫ ω,
              Finset.sum A (fun a ↦
                (Nat.multinomial (Finset.univ : Finset (Fin n)) a : ℝ) *
                  (∏ i : Fin n, X i ω ^ a i)) ∂P := by
              refine integral_congr_ae <| Filter.Eventually.of_forall fun ω ↦ ?_
              have hreindex :
                  (∑ i ∈ Finset.range n, X i ω) = ∑ i : Fin n, X i ω :=
                (Fin.sum_univ_eq_sum_range (f := fun i : ℕ ↦ X i ω) n).symm
              simpa [A, hreindex] using (Finset.sum_pow_eq_sum_piAntidiag
                (s := (Finset.univ : Finset (Fin n))) (f := fun i ↦ X i ω) m)
      _ =
          Finset.sum A (fun a ↦
            ∫ ω,
              (Nat.multinomial (Finset.univ : Finset (Fin n)) a : ℝ) *
                (∏ i : Fin n, X i ω ^ a i) ∂P) := by
            simpa using
              (MeasureTheory.integral_finset_sum
                (μ := P)
                (s := A)
                (f := fun a ω ↦
                  (Nat.multinomial (Finset.univ : Finset (Fin n)) a : ℝ) *
                    (∏ i : Fin n, X i ω ^ a i))
                (fun a ha ↦ (hprofileIntegrable a ha).const_mul _))
      _ = Finset.sum A summand := by
            refine Finset.sum_congr rfl ?_
            intro a ha
            dsimp [summand]
            rw [MeasureTheory.integral_const_mul]
  have hvanishOne :
      Finset.sum (A.filter (fun a ↦ ∃ i : Fin n, a i = 1)) summand = 0 := by
    -- Proof comment: every profile with an exponent `1` contributes a centered first-moment
    -- factor, so its whole mixed moment vanishes.
    refine Finset.sum_eq_zero ?_
    intro a ha
    rcases (Finset.mem_filter.mp ha).2 with ⟨i, hi⟩
    simp [summand, profileMoment_eq_zero_of_hasExponentOne
      (X := X) (P := P) hindep hident h0 (a := a) hi]
  have hsplitNoOne :
      Finset.sum A summand = Finset.sum (A.filter noOne) summand := by
    -- Proof comment: after splitting the profile sum by the presence of an exponent `1`, the
    -- killed block disappears and only the non-singleton profiles remain.
    calc
      Finset.sum A summand
          = Finset.sum (A.filter (fun a ↦ ∃ i : Fin n, a i = 1)) summand +
              Finset.sum (A.filter noOne) summand := by
                simpa [noOne] using
                  (Finset.sum_filter_add_sum_filter_not
                    (s := A) (p := fun a : Fin n → ℕ ↦ ∃ i : Fin n, a i = 1) (f := summand)).symm
      _ = Finset.sum (A.filter noOne) summand := by rw [hvanishOne, zero_add]
  have hsplitPairRemainder :
      Finset.sum (A.filter noOne) summand =
        Finset.sum pairBlock summand + Finset.sum remainderBlock summand := by
    -- Proof comment: split the non-singleton profiles into the maximal-support pair block and the
    -- smaller-support remainder that will be estimated crudely.
    simpa [pairBlock, remainderBlock] using
      (Finset.sum_filter_add_sum_filter_not
        (s := A.filter noOne) (p := fun a : Fin n → ℕ ↦ (supp a).card = k) (f := summand)).symm
  have hpairSupportData :
      ∀ {a : Fin n → ℕ}, a ∈ pairBlock →
        supp a ∈ (Finset.univ : Finset (Fin n)).powersetCard k ∧ a = Fin.pairProfile (supp a) := by
    intro a ha
    have ha_mem : a ∈ A.filter noOne := (Finset.mem_filter.mp ha).1
    have haA : a ∈ A := (Finset.mem_filter.mp ha_mem).1
    have hnoOnePred : noOne a := (Finset.mem_filter.mp ha_mem).2
    have hnoOne :
        ∀ i : Fin n, a i ≠ 1 := by
      intro i hi
      exact hnoOnePred ⟨i, hi⟩
    have hsupp : (supp a).card = k := (Finset.mem_filter.mp ha).2
    simpa [supp] using
      (Fin.profile_eq_pairProfile_of_even_sum_support_eq (k := k) (a := a)
        (by simpa [A] using haA) hnoOne hsupp)
  have hpairSummand :
      ∀ {a : Fin n → ℕ}, a ∈ pairBlock →
        summand a =
          (Nat.multinomial (Finset.univ : Finset (Fin n)) (Fin.pairProfile (supp a)) : ℝ) *
            (∫ ω, ∏ i : Fin n, X i ω ^ Fin.pairProfile (supp a) i ∂P) := by
    intro a ha
    simpa [summand] using congrArg summand (hpairSupportData ha).2
  have hpairBlock :
      Finset.sum pairBlock summand =
        Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k) (fun s ↦
          (Nat.multinomial (Finset.univ : Finset (Fin n)) (Fin.pairProfile s) : ℝ) *
            (∫ ω, ∏ i : Fin n, X i ω ^ Fin.pairProfile s i ∂P)) := by
    -- Proof comment: use the support map `a ↦ supp a` to transport the maximal-support block
    -- exactly to the pure pair profiles indexed by `k`-subsets.
    refine Finset.sum_bij (fun a _ ↦ supp a) ?_ ?_ ?_ ?_
    · intro a ha
      exact (hpairSupportData ha).1
    · intro a ha b hb hab
      have hsupp_eq : supp a = supp b := by
        simpa using hab
      rw [(hpairSupportData ha).2, (hpairSupportData hb).2, hsupp_eq]
    · intro s hs
      rcases Fin.pairProfile_mem_evenPairBlock (k := k) (n := n) hs with ⟨hs_mem, hs_support⟩
      refine ⟨Fin.pairProfile s, ?_, ?_⟩
      · simpa [pairBlock, A, noOne, supp, m] using hs_mem
      · simpa [supp] using hs_support
    · intro a ha
      exact hpairSummand ha
  have hpairMain :
      Finset.sum pairBlock summand = Acoeff * (n.choose k : ℝ) := by
    -- Proof comment: after the support bijection, the exact pair block is the previously closed
    -- pure-pair contribution with coefficient `n.choose k`.
    calc
      Finset.sum pairBlock summand
          = Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k) (fun s ↦
              (Nat.multinomial (Finset.univ : Finset (Fin n)) (Fin.pairProfile s) : ℝ) *
                (∫ ω, ∏ i : Fin n, X i ω ^ Fin.pairProfile s i ∂P)) := hpairBlock
      _ = Acoeff * (n.choose k : ℝ) := by
            simpa [Acoeff, m] using
              (pairProfilesContribution_eq_chooseMainTerm
                (X := X) (P := P) hindep hident (k := k) (n := n))
  have hremainderSupport :
      ∀ {a : Fin n → ℕ}, a ∈ remainderBlock → (supp a).card ≤ k - 1 := by
    intro a ha
    have ha_mem : a ∈ A.filter noOne := (Finset.mem_filter.mp ha).1
    have haA : a ∈ A := (Finset.mem_filter.mp ha_mem).1
    have hnoOnePred : noOne a := (Finset.mem_filter.mp ha_mem).2
    have hne : (supp a).card ≠ k := (Finset.mem_filter.mp ha).2
    rcases Fin.evenProfileTrichotomy (k := k) (a := a) (by simpa [A] using haA) with
      hOne | hPair | hSmall
    · exact False.elim (hnoOnePred hOne)
    · have hPairData :
          supp a ∈ (Finset.univ : Finset (Fin n)).powersetCard k ∧ a = Fin.pairProfile (supp a) := by
        simpa [supp] using hPair
      exact False.elim (hne ((Finset.mem_powersetCard.mp hPairData.1).2))
    · simpa [supp] using hSmall
  have hsmallCount_nat :
      smallBlock.card ≤ Csmall * n ^ (k - 1) := by
    -- Proof comment: the previously established support-count bound applies directly to all
    -- profiles with support cardinality at most `k - 1`.
    simpa [smallBlock, A, supp, Csmall, m] using
      (Classical.choose_spec
        (Fin.card_piAntidiag_support_le_bound (m := m) (r := k - 1) hm) n)
  have hremainderSubset : remainderBlock ⊆ smallBlock := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1,
      hremainderSupport ha⟩
  have hremainderCount_nat :
      remainderBlock.card ≤ Csmall * n ^ (k - 1) := by
    exact (Finset.card_le_card hremainderSubset).trans hsmallCount_nat
  have hremainderCount :
      (((remainderBlock.card : ℕ) : ℝ)) ≤ (Csmall : ℝ) * (n : ℝ) ^ (k - 1) := by
    exact_mod_cast hremainderCount_nat
  have hsummandAbs :
      ∀ {a : Fin n → ℕ}, a ∈ A → |summand a| ≤ E := by
    intro a ha
    have hmult_nonneg :
        0 ≤ (Nat.multinomial (Finset.univ : Finset (Fin n)) a : ℝ) := by
      positivity
    calc
      |summand a|
          = (Nat.multinomial (Finset.univ : Finset (Fin n)) a : ℝ) *
              |∫ ω, ∏ i : Fin n, X i ω ^ a i ∂P| := by
                dsimp [summand]
                rw [abs_mul, abs_of_nonneg hmult_nonneg]
      _ ≤ (Nat.multinomial (Finset.univ : Finset (Fin n)) a : ℝ) *
            (degreeMomentEnvelope (X := X) (P := P) m ^ m) := by
              exact mul_le_mul_of_nonneg_left
                (absProfileMoment_le_degreeEnvelope
                  (X := X) (P := P) hindep hident h_moments a (by simpa [A] using ha))
                hmult_nonneg
      _ ≤ (Nat.factorial m : ℝ) * (degreeMomentEnvelope (X := X) (P := P) m ^ m) := by
            have hmult_le :
                (Nat.multinomial (Finset.univ : Finset (Fin n)) a : ℝ) ≤
                  (Nat.factorial m : ℝ) := by
              exact_mod_cast
                (Fin.multinomial_le_factorial_of_mem_piAntidiag (a := a) (by simpa [A] using ha))
            exact mul_le_mul_of_nonneg_right hmult_le
              (pow_nonneg (degreeMomentEnvelope_nonneg (X := X) (P := P) m) _)
      _ = E := by rfl
  have hremainderAbs :
      |Finset.sum remainderBlock summand| ≤ ((Csmall : ℝ) * E) * (n : ℝ) ^ (k - 1) := by
    -- Proof comment: on the remainder block, bound each profile uniformly by the factorial
    -- envelope and then count how many small-support profiles remain.
    calc
      |Finset.sum remainderBlock summand|
          ≤ Finset.sum remainderBlock (fun a ↦ |summand a|) := by
              simpa using
                (Finset.abs_sum_le_sum_abs
                  (s := remainderBlock) (f := summand))
      _ ≤ Finset.sum remainderBlock (fun _ ↦ E) := by
            refine Finset.sum_le_sum ?_
            intro a ha
            exact hsummandAbs ((Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
      _ = (((remainderBlock.card : ℕ) : ℝ)) * E := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Csmall : ℝ) * (n : ℝ) ^ (k - 1)) * E := by
            exact mul_le_mul_of_nonneg_right hremainderCount hE_nonneg
      _ = ((Csmall : ℝ) * E) * (n : ℝ) ^ (k - 1) := by
            ring
  have htarget_eq :
      targetTerm = Acoeff * ((n : ℝ) ^ k / (Nat.factorial k : ℝ)) := by
    dsimp [targetTerm, Acoeff, m]
    field_simp
  have hpairGap :
      |Finset.sum pairBlock summand - targetTerm| ≤
        (Acoeff * Cchoose) * (n : ℝ) ^ (k - 1) := by
    -- Proof comment: factor the exact pair contribution against the textbook leading term so
    -- the remaining scalar gap is exactly the `choose` versus `n^k / k!` estimate.
    rw [hpairMain, htarget_eq]
    calc
      |Acoeff * (n.choose k : ℝ) - Acoeff * ((n : ℝ) ^ k / (Nat.factorial k : ℝ))|
          = |Acoeff * ((n.choose k : ℝ) - (n : ℝ) ^ k / (Nat.factorial k : ℝ))| := by
              congr 1
              ring
      _ = Acoeff * |(n.choose k : ℝ) - (n : ℝ) ^ k / (Nat.factorial k : ℝ)| := by
            rw [abs_mul, abs_of_nonneg hAcoeff_nonneg]
      _ ≤ Acoeff * (Cchoose * (n : ℝ) ^ (k - 1)) := by
            exact mul_le_mul_of_nonneg_left (hchooseBound n) hAcoeff_nonneg
      _ = (Acoeff * Cchoose) * (n : ℝ) ^ (k - 1) := by
            ring
  have hmain :
      |∫ ω, (Finset.sum (Finset.range n) (fun i ↦ X i ω)) ^ m ∂P - targetTerm| ≤
        d (2 * k) * (n : ℝ) ^ (k - 1) := by
    -- Proof comment: after replacing the maximal-support block by the exact pair contribution,
    -- the target error splits into the `choose` gap and the small-support remainder estimate.
    calc
      |∫ ω, (Finset.sum (Finset.range n) (fun i ↦ X i ω)) ^ m ∂P - targetTerm|
          = |((Finset.sum pairBlock summand) - targetTerm) +
              Finset.sum remainderBlock summand| := by
                rw [hexpand, hsplitNoOne, hsplitPairRemainder]
                ring
      _ ≤ |(Finset.sum pairBlock summand) - targetTerm| +
            |Finset.sum remainderBlock summand| := by
            simpa using
                abs_add_le
                  ((Finset.sum pairBlock summand) - targetTerm)
                  (Finset.sum remainderBlock summand)
      _ ≤ (Acoeff * Cchoose) * (n : ℝ) ^ (k - 1) +
            ((Csmall : ℝ) * E) * (n : ℝ) ^ (k - 1) := by
              exact add_le_add hpairGap hremainderAbs
      _ = (((Csmall : ℝ) * E) + Acoeff * Cchoose) * (n : ℝ) ^ (k - 1) := by
            ring
      _ = d (2 * k) * (n : ℝ) ^ (k - 1) := by
            rw [hd_eval]
  simpa [m, targetTerm] using hmain

end ProbabilityTheory
