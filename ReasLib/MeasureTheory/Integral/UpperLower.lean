/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Upper and lower integrals

The upper integral of a real-valued function is the infimum of the integrals of its
pointwise integrable majorants. The lower integral is the supremum using integrable
minorants. Both take values in the extended real line.

Negation exchanges the two integrals and reverses their signs. If they agree at a finite
value, the function is integrable and its integral equals that value. The module also
proves invariance of the integral under reflection of a measurable Euclidean domain.

## References

* Terence Tao, *Analysis II*, Section 8.3.
-/

@[expose] public section

namespace MeasureTheory

/-- The upper and lower integrals are the infimum and supremum of the integrals of pointwise integrable majorants and minorants, respectively. -/
noncomputable def upperLowerIntegrals {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (f : Ω → ℝ) : EReal × EReal :=
  (sInf {I : EReal | ∃ g : Ω → ℝ, MeasureTheory.Integrable g μ ∧
      (∀ x : Ω, f x ≤ g x) ∧ I = (∫ x, g x ∂ μ : ℝ)},
    sSup {I : EReal | ∃ g : Ω → ℝ, MeasureTheory.Integrable g μ ∧
      (∀ x : Ω, g x ≤ f x) ∧ I = (∫ x, g x ∂ μ : ℝ)})

/-- The upper component is the infimum of integrals of pointwise integrable majorants. -/
theorem upperLowerIntegrals_fst {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (f : Ω → ℝ) :
    (upperLowerIntegrals μ f).1 =
      sInf {I : EReal | ∃ g : Ω → ℝ, MeasureTheory.Integrable g μ ∧
        (∀ x : Ω, f x ≤ g x) ∧ I = (∫ x, g x ∂ μ : ℝ)} := rfl

/-- The lower component is the supremum of integrals of pointwise integrable minorants. -/
theorem upperLowerIntegrals_snd {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (f : Ω → ℝ) :
    (upperLowerIntegrals μ f).2 =
      sSup {I : EReal | ∃ g : Ω → ℝ, MeasureTheory.Integrable g μ ∧
        (∀ x : Ω, g x ≤ f x) ∧ I = (∫ x, g x ∂ μ : ℝ)} := rfl

/-- An integrable majorant of a negated function corresponds, after negation, to an integrable minorant of the original function. -/
private lemma upperCandidate_neg_iff_lowerCandidate
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (f : Ω → ℝ) (I : EReal) :
    (I ∈ {J : EReal | ∃ g : Ω → ℝ,
      MeasureTheory.Integrable g μ ∧
      (∀ x : Ω, (-f x) ≤ g x) ∧
      J = (∫ x, g x ∂ μ : ℝ)}) ↔
    (-I ∈ {J : EReal | ∃ g : Ω → ℝ,
      MeasureTheory.Integrable g μ ∧
      (∀ x : Ω, g x ≤ f x) ∧
      J = (∫ x, g x ∂ μ : ℝ)}) := by
  constructor
  · rintro ⟨g, hgInt, hMajor, hI⟩
    refine ⟨(fun x => -g x), hgInt.neg, ?_, ?_⟩
    · intro x
      simpa using (neg_le_neg (hMajor x))
    · calc
        -I = -((∫ x, g x ∂ μ : ℝ) : EReal) := by
          simpa [hI]
        _ = ((∫ x, (-g x) ∂ μ : ℝ) : EReal) := by
          simp [MeasureTheory.integral_neg]
  · rintro ⟨g, hgInt, hMinor, hNegI⟩
    refine ⟨(fun x => -g x), hgInt.neg, ?_, ?_⟩
    · intro x
      exact neg_le_neg (hMinor x)
    · calc
        I = -(-I) := by simp
        _ = -((∫ x, g x ∂ μ : ℝ) : EReal) := by
          simpa [hNegI]
        _ = ((∫ x, (-g x) ∂ μ : ℝ) : EReal) := by
          simp [MeasureTheory.integral_neg]

/-- An integrable minorant of a negated function corresponds, after negation, to an integrable majorant of the original function. -/
private lemma lowerCandidate_neg_iff_upperCandidate
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (f : Ω → ℝ) (I : EReal) :
    (I ∈ {J : EReal | ∃ g : Ω → ℝ,
      MeasureTheory.Integrable g μ ∧
      (∀ x : Ω, g x ≤ (-f x)) ∧
      J = (∫ x, g x ∂ μ : ℝ)}) ↔
    (-I ∈ {J : EReal | ∃ g : Ω → ℝ,
      MeasureTheory.Integrable g μ ∧
      (∀ x : Ω, f x ≤ g x) ∧
      J = (∫ x, g x ∂ μ : ℝ)}) := by
  constructor
  · rintro ⟨g, hgInt, hMinor, hI⟩
    refine ⟨(fun x => -g x), hgInt.neg, ?_, ?_⟩
    · intro x
      simpa using (neg_le_neg (hMinor x))
    · calc
        -I = -((∫ x, g x ∂ μ : ℝ) : EReal) := by
          simpa [hI]
        _ = ((∫ x, (-g x) ∂ μ : ℝ) : EReal) := by
          simp [MeasureTheory.integral_neg]
  · rintro ⟨g, hgInt, hMajor, hNegI⟩
    refine ⟨(fun x => -g x), hgInt.neg, ?_, ?_⟩
    · intro x
      exact neg_le_neg (hMajor x)
    · calc
        I = -(-I) := by simp
        _ = -((∫ x, g x ∂ μ : ℝ) : EReal) := by
          simpa [hNegI]
        _ = ((∫ x, (-g x) ∂ μ : ℝ) : EReal) := by
          simp [MeasureTheory.integral_neg]

/-- Negating a real-valued function exchanges and negates its upper and lower integrals. -/
lemma upperLowerIntegrals_neg
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (f : Ω → ℝ) :
    (upperLowerIntegrals μ (fun x => -f x)).1 =
        -(upperLowerIntegrals μ f).2 ∧
      (upperLowerIntegrals μ (fun x => -f x)).2 =
        -(upperLowerIntegrals μ f).1 := by
  let upperSet : Set EReal := {I : EReal | ∃ g : Ω → ℝ, MeasureTheory.Integrable g μ ∧
    (∀ x : Ω, f x ≤ g x) ∧ I = (∫ x, g x ∂ μ : ℝ)}
  let lowerSet : Set EReal := {I : EReal | ∃ g : Ω → ℝ, MeasureTheory.Integrable g μ ∧
    (∀ x : Ω, g x ≤ f x) ∧ I = (∫ x, g x ∂ μ : ℝ)}
  let negUpperSet : Set EReal := {I : EReal | ∃ g : Ω → ℝ, MeasureTheory.Integrable g μ ∧
    (∀ x : Ω, (-f x) ≤ g x) ∧ I = (∫ x, g x ∂ μ : ℝ)}
  let negLowerSet : Set EReal := {I : EReal | ∃ g : Ω → ℝ, MeasureTheory.Integrable g μ ∧
    (∀ x : Ω, g x ≤ (-f x)) ∧ I = (∫ x, g x ∂ μ : ℝ)}
  have hNegUpperSet : negUpperSet = -lowerSet := by
    ext I
    constructor
    · intro hI
      have hTransport : I ∈ negUpperSet ↔ -I ∈ lowerSet := by
        simpa [negUpperSet, lowerSet] using
          (upperCandidate_neg_iff_lowerCandidate μ f I)
      exact (Set.mem_neg).2 ((hTransport.mp hI))
    · intro hI
      have hTransport : I ∈ negUpperSet ↔ -I ∈ lowerSet := by
        simpa [negUpperSet, lowerSet] using
          (upperCandidate_neg_iff_lowerCandidate μ f I)
      exact hTransport.mpr ((Set.mem_neg).1 hI)
  have hNegLowerSet : negLowerSet = -upperSet := by
    ext I
    constructor
    · intro hI
      have hTransport : I ∈ negLowerSet ↔ -I ∈ upperSet := by
        simpa [negLowerSet, upperSet] using
          (lowerCandidate_neg_iff_upperCandidate μ f I)
      exact (Set.mem_neg).2 ((hTransport.mp hI))
    · intro hI
      have hTransport : I ∈ negLowerSet ↔ -I ∈ upperSet := by
        simpa [negLowerSet, upperSet] using
          (lowerCandidate_neg_iff_upperCandidate μ f I)
      exact hTransport.mpr ((Set.mem_neg).1 hI)
  have hSInfNeg : ∀ s : Set EReal, sInf (-s) = -sSup s := by
    intro s
    apply le_antisymm
    · have hUpper : sSup s ≤ -sInf (-s) := by
        refine sSup_le ?_
        intro b hb
        have hsInf : sInf (-s) ≤ -b := sInf_le ((Set.neg_mem_neg).2 hb)
        exact (EReal.le_neg).2 hsInf
      exact (EReal.le_neg).2 hUpper
    · refine le_sInf ?_
      intro b hb
      have hSup : -b ≤ sSup s := le_sSup ((Set.mem_neg).1 hb)
      exact (EReal.neg_le).2 hSup
  have hSSupNeg : ∀ s : Set EReal, sSup (-s) = -sInf s := by
    intro s
    apply le_antisymm
    · refine sSup_le ?_
      intro b hb
      have hsInf : sInf s ≤ -b := sInf_le ((Set.mem_neg).1 hb)
      exact (EReal.le_neg).2 hsInf
    · have hLower : -sSup (-s) ≤ sInf s := by
        refine le_sInf ?_
        intro b hb
        have hSup : -b ≤ sSup (-s) := le_sSup ((Set.neg_mem_neg).2 hb)
        exact (EReal.neg_le).2 hSup
      exact (EReal.neg_le).2 hLower
  constructor
  · calc
      (upperLowerIntegrals μ (fun x => -f x)).1 = sInf negUpperSet := by
        simp [upperLowerIntegrals, negUpperSet]
      _ = sInf (-lowerSet) := by simpa [hNegUpperSet]
      _ = -sSup lowerSet := hSInfNeg lowerSet
      _ = -(upperLowerIntegrals μ f).2 := by
        simp [upperLowerIntegrals, lowerSet]
  · calc
      (upperLowerIntegrals μ (fun x => -f x)).2 = sSup negLowerSet := by
        simp [upperLowerIntegrals, negLowerSet]
      _ = sSup (-upperSet) := by simpa [hNegLowerSet]
      _ = -sInf upperSet := hSSupNeg upperSet
      _ = -(upperLowerIntegrals μ f).1 := by
        simp [upperLowerIntegrals, upperSet]

/-- If the upper and lower integrals of a real-valued function both equal a finite real number, the function is integrable and its integral equals that number. -/
theorem integrable_and_integral_eq_of_upperLowerIntegrals_eq
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (f : Ω → ℝ) (A : ℝ)
    (hUpper : (upperLowerIntegrals μ f).1 = (A : EReal))
    (hLower : (upperLowerIntegrals μ f).2 = (A : EReal)) :
    MeasureTheory.Integrable f μ ∧ (∫ x, f x ∂ μ) = A := by
  classical
  let upperSet : Set EReal := {I : EReal | ∃ g : Ω → ℝ, MeasureTheory.Integrable g μ ∧
    (∀ x : Ω, f x ≤ g x) ∧ I = (∫ x, g x ∂ μ : ℝ)}
  let lowerSet : Set EReal := {I : EReal | ∃ g : Ω → ℝ, MeasureTheory.Integrable g μ ∧
    (∀ x : Ω, g x ≤ f x) ∧ I = (∫ x, g x ∂ μ : ℝ)}
  have hUpperSet : sInf upperSet = (A : EReal) := by
    simpa [upperLowerIntegrals, upperSet, lowerSet] using hUpper
  have hLowerSet : sSup lowerSet = (A : EReal) := by
    simpa [upperLowerIntegrals, upperSet, lowerSet] using hLower
  have hUpperApprox :
      ∀ ε : ℝ, 0 < ε → ∃ h : Ω → ℝ, MeasureTheory.Integrable h μ ∧
        (∀ x : Ω, f x ≤ h x) ∧
          (((∫ x, h x ∂ μ : ℝ) : EReal) < ((A + ε : ℝ) : EReal)) := by
    intro ε hε
    by_contra hnot
    have hNoElt : ¬ ∃ b ∈ upperSet, b < ((A + ε : ℝ) : EReal) := by
      intro hExists
      rcases hExists with ⟨b, hb, hbLt⟩
      rcases hb with ⟨h, hhInt, hhLe, hEq⟩
      exact hnot ⟨h, hhInt, hhLe, by simpa [hEq] using hbLt⟩
    have hall : ∀ b ∈ upperSet, ((A + ε : ℝ) : EReal) ≤ b := by
      intro b hb
      by_contra hle
      exact hNoElt ⟨b, hb, lt_of_not_ge hle⟩
    have hle : ((A + ε : ℝ) : EReal) ≤ sInf upperSet := le_sInf hall
    have hleA : ((A + ε : ℝ) : EReal) ≤ (A : EReal) := by
      simpa [hUpperSet] using hle
    have hreal : A + ε ≤ A := by
      exact_mod_cast hleA
    linarith
  have hLowerApprox :
      ∀ ε : ℝ, 0 < ε → ∃ g : Ω → ℝ, MeasureTheory.Integrable g μ ∧
        (∀ x : Ω, g x ≤ f x) ∧
          (((A - ε : ℝ) : EReal) < ((∫ x, g x ∂ μ : ℝ) : EReal)) := by
    intro ε hε
    by_contra hnot
    have hNoElt : ¬ ∃ b ∈ lowerSet, ((A - ε : ℝ) : EReal) < b := by
      intro hExists
      rcases hExists with ⟨b, hb, hbLt⟩
      rcases hb with ⟨g, hgInt, hgLe, hEq⟩
      exact hnot ⟨g, hgInt, hgLe, by simpa [hEq] using hbLt⟩
    have hall : ∀ b ∈ lowerSet, b ≤ ((A - ε : ℝ) : EReal) := by
      intro b hb
      by_contra hle
      exact hNoElt ⟨b, hb, lt_of_not_ge hle⟩
    have hle : sSup lowerSet ≤ ((A - ε : ℝ) : EReal) := sSup_le hall
    have hleA : (A : EReal) ≤ ((A - ε : ℝ) : EReal) := by
      simpa [hLowerSet] using hle
    have hreal : A ≤ A - ε := by
      exact_mod_cast hleA
    linarith
  let ratRange : Set EReal := Set.range (fun q : ℚ => ((q : ℝ) : EReal))
  have hRatCountable : ratRange.Countable := by
    dsimp [ratRange]
    simpa [Set.image_univ] using
      ((Set.to_countable (Set.univ : Set ℚ)).image (fun q : ℚ => ((q : ℝ) : EReal)))
  have hRatDense : Dense ratRange := by
    dsimp [ratRange]
    simpa [DenseRange] using (EReal.denseRange_ratCast : DenseRange (fun q : ℚ => ((q : ℝ) : EReal)))
  have hfAEMeasurable : AEMeasurable f μ := by
    have hfE : AEMeasurable (fun x : Ω => (f x : EReal)) μ := by
      refine
        MeasureTheory.aemeasurable_of_exist_almost_disjoint_supersets μ ratRange hRatCountable
          hRatDense (fun x : Ω => (f x : EReal)) ?_
      intro p hp q hq hpq
      rcases hp with ⟨pRat, rfl⟩
      rcases hq with ⟨qRat, rfl⟩
      have hpqReal : (pRat : ℝ) < qRat := by
        simpa using (EReal.coe_lt_coe_iff.mp hpq)
      have hpqPos : 0 < (qRat : ℝ) - pRat := sub_pos.mpr hpqReal
      have hPairs :
          ∀ n : ℕ, ∃ g h : Ω → ℝ, MeasureTheory.Integrable g μ ∧ MeasureTheory.Integrable h μ ∧
            (∀ x : Ω, g x ≤ f x) ∧ (∀ x : Ω, f x ≤ h x) ∧
              ((∫ x, h x ∂ μ) - ∫ x, g x ∂ μ < ((qRat : ℝ) - pRat) / (n + 1 : ℝ)) := by
        intro n
        let ε : ℝ := ((qRat : ℝ) - pRat) / (2 * (n + 1 : ℝ))
        have hεPos : 0 < ε := by
          dsimp [ε]
          positivity
        rcases hLowerApprox ε hεPos with ⟨g, hgInt, hgLe, hgBound⟩
        rcases hUpperApprox ε hεPos with ⟨h, hhInt, hhLe, hhBound⟩
        have hgReal : A - ε < ∫ x, g x ∂ μ := by
          exact_mod_cast hgBound
        have hhReal : ∫ x, h x ∂ μ < A + ε := by
          exact_mod_cast hhBound
        have hGap : (∫ x, h x ∂ μ) - ∫ x, g x ∂ μ < ((qRat : ℝ) - pRat) / (n + 1 : ℝ) := by
          have hGapAux : (∫ x, h x ∂ μ) - ∫ x, g x ∂ μ < (A + ε) - (A - ε) := by
            exact sub_lt_sub hhReal hgReal
          have hTwoEps : (A + ε) - (A - ε) = ((qRat : ℝ) - pRat) / (n + 1 : ℝ) := by
            have hn : (n + 1 : ℝ) ≠ 0 := by positivity
            dsimp [ε]
            field_simp [hn]
            ring
          exact hTwoEps ▸ hGapAux
        exact ⟨g, h, hgInt, hhInt, hgLe, hhLe, hGap⟩
      choose g h hgInt hhInt hgLe hhLe hGap using hPairs
      let rawU : ℕ → Set Ω := fun n => {x : Ω | g n x < pRat}
      let rawV : ℕ → Set Ω := fun n => {x : Ω | (qRat : ℝ) < h n x}
      have hRawUNull : ∀ n : ℕ, MeasureTheory.NullMeasurableSet (rawU n) μ := by
        intro n
        dsimp [rawU]
        exact (hgInt n).aemeasurable.nullMeasurable measurableSet_Iio
      have hRawVNull : ∀ n : ℕ, MeasureTheory.NullMeasurableSet (rawV n) μ := by
        intro n
        dsimp [rawV]
        exact (hhInt n).aemeasurable.nullMeasurable measurableSet_Ioi
      choose u huSub huMeas huAE using
        fun n => (hRawUNull n).exists_measurable_superset_ae_eq
      choose v hvSub hvMeas hvAE using
        fun n => (hRawVNull n).exists_measurable_superset_ae_eq
      let U : Set Ω := ⋂ n : ℕ, u n
      let V : Set Ω := ⋂ n : ℕ, v n
      have hUMeas : MeasurableSet U := by
        dsimp [U]
        exact MeasurableSet.iInter huMeas
      have hVMeas : MeasurableSet V := by
        dsimp [V]
        exact MeasurableSet.iInter hvMeas
      have hSubsetU : {x : Ω | (f x : EReal) < (((pRat : ℝ) : EReal))} ⊆ U := by
        intro x hx
        have hxAll : ∀ k : ℕ, x ∈ u k := by
          intro k
          refine huSub k ?_
          dsimp [rawU]
          exact lt_of_le_of_lt (hgLe k x) (by exact_mod_cast hx)
        exact (Set.mem_iInter.2 hxAll)
      have hSubsetV : {x : Ω | (((qRat : ℝ) : EReal)) < (f x : EReal)} ⊆ V := by
        intro x hx
        have hxAll : ∀ k : ℕ, x ∈ v k := by
          intro k
          refine hvSub k ?_
          dsimp [rawV]
          exact lt_of_lt_of_le (by exact_mod_cast hx) (hhLe k x)
        exact (Set.mem_iInter.2 hxAll)
      have hRawInterBound : ∀ n : ℕ, μ (rawU n ∩ rawV n) ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
        intro n
        let Tn : Set Ω := {x : Ω |
          ENNReal.ofReal ((qRat : ℝ) - pRat) ≤ ENNReal.ofReal (h n x - g n x)}
        have hRawSub : rawU n ∩ rawV n ⊆ Tn := by
          intro x hx
          dsimp [rawU, rawV, Tn] at hx ⊢
          have hxLeft : g n x < (pRat : ℝ) := hx.1
          have hxRight : (qRat : ℝ) < h n x := hx.2
          have hdiff : (qRat : ℝ) - pRat < h n x - g n x := by
            linarith
          exact ENNReal.ofReal_le_ofReal (le_of_lt hdiff)
        have hNonneg : 0 ≤ᵐ[μ] fun x : Ω => h n x - g n x := by
          refine Filter.Eventually.of_forall ?_
          intro x
          exact sub_nonneg.mpr (le_trans (hgLe n x) (hhLe n x))
        have hDiffInt : MeasureTheory.Integrable (fun x : Ω => h n x - g n x) μ :=
          (hhInt n).sub (hgInt n)
        have hFMeas : AEMeasurable (fun x : Ω => ENNReal.ofReal (h n x - g n x)) μ :=
          hDiffInt.aemeasurable.ennreal_ofReal
        have hMarkov :
            μ Tn ≤
              (∫⁻ x : Ω, ENNReal.ofReal (h n x - g n x) ∂ μ) /
                ENNReal.ofReal ((qRat : ℝ) - pRat) := by
          refine MeasureTheory.meas_ge_le_lintegral_div hFMeas ?_ ?_
          · exact (ne_of_gt (ENNReal.ofReal_pos.mpr hpqPos))
          · simp
        have hLIntEq :
            ∫⁻ x : Ω, ENNReal.ofReal (h n x - g n x) ∂ μ =
              ENNReal.ofReal (∫ x : Ω, (h n x - g n x) ∂ μ) := by
          symm
          exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hDiffInt hNonneg
        have hLIntLe :
            ∫⁻ x : Ω, ENNReal.ofReal (h n x - g n x) ∂ μ ≤
              ENNReal.ofReal (((qRat : ℝ) - pRat) / (n + 1 : ℝ)) := by
          have hIntSub :
              (∫ x : Ω, (h n x - g n x) ∂ μ) = (∫ x, h n x ∂ μ) - ∫ x, g n x ∂ μ := by
            simpa using MeasureTheory.integral_sub (hhInt n) (hgInt n)
          rw [hLIntEq]
          rw [hIntSub]
          exact ENNReal.ofReal_le_ofReal (le_of_lt (hGap n))
        have hRatio :
            ENNReal.ofReal (((qRat : ℝ) - pRat) / (n + 1 : ℝ)) /
                ENNReal.ofReal ((qRat : ℝ) - pRat) =
              ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
          calc
            ENNReal.ofReal (((qRat : ℝ) - pRat) / (n + 1 : ℝ)) /
                ENNReal.ofReal ((qRat : ℝ) - pRat) =
                ENNReal.ofReal ((((qRat : ℝ) - pRat) / (n + 1 : ℝ)) / ((qRat : ℝ) - pRat)) := by
                  symm
                  exact ENNReal.ofReal_div_of_pos hpqPos
            _ = ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
                  congr 1
                  field_simp [hpqPos.ne']
        calc
          μ (rawU n ∩ rawV n) ≤ μ Tn := MeasureTheory.measure_mono hRawSub
          _ ≤
              (∫⁻ x : Ω, ENNReal.ofReal (h n x - g n x) ∂ μ) /
                ENNReal.ofReal ((qRat : ℝ) - pRat) := hMarkov
          _ ≤ ENNReal.ofReal (((qRat : ℝ) - pRat) / (n + 1 : ℝ)) /
                ENNReal.ofReal ((qRat : ℝ) - pRat) := by
                gcongr
          _ = ENNReal.ofReal (1 / (n + 1 : ℝ)) := hRatio
      have hUVBound : ∀ n : ℕ, μ (U ∩ V) ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
        intro n
        have hSub : U ∩ V ⊆ u n ∩ v n := by
          intro x hx
          have hxU : x ∈ U := hx.1
          have hxV : x ∈ V := hx.2
          have hxUn : x ∈ u n := by
            exact (Set.mem_iInter.1 (by simpa [U] using hxU)) n
          have hxVn : x ∈ v n := by
            exact (Set.mem_iInter.1 (by simpa [V] using hxV)) n
          exact ⟨hxUn, hxVn⟩
        calc
          μ (U ∩ V) ≤ μ (u n ∩ v n) := MeasureTheory.measure_mono hSub
          _ = μ (rawU n ∩ rawV n) := by
                exact MeasureTheory.measure_congr ((huAE n).inter (hvAE n))
          _ ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) := hRawInterBound n
      have hInvTendsto :
          Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ))) Filter.atTop (nhds 0) := by
        simpa using!
          (ENNReal.continuous_ofReal.tendsto 0).comp
            (tendsto_one_div_add_atTop_nhds_zero_nat :
              Filter.Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) Filter.atTop (nhds 0))
      have hUVleZero : μ (U ∩ V) ≤ 0 := by
        have hConst :
            Filter.Tendsto (fun _ : ℕ => μ (U ∩ V)) Filter.atTop (nhds (μ (U ∩ V))) :=
          tendsto_const_nhds
        exact le_of_tendsto_of_tendsto hConst hInvTendsto (Filter.Eventually.of_forall hUVBound)
      have hUVZero : μ (U ∩ V) = 0 := le_antisymm hUVleZero bot_le
      exact ⟨U, V, hUMeas, hVMeas, hSubsetU, hSubsetV, hUVZero⟩
    have hfToReal : AEMeasurable (fun x : Ω => ((f x : EReal).toReal)) μ :=
      hfE.ereal_toReal
    simpa using hfToReal
  have hOnePos : (0 : ℝ) < 1 := by norm_num
  rcases hLowerApprox 1 hOnePos with ⟨g0, hg0Int, hg0Le, hg0Bound⟩
  rcases hUpperApprox 1 hOnePos with ⟨h0, hh0Int, hh0Le, hh0Bound⟩
  have hfInt : MeasureTheory.Integrable f μ :=
    MeasureTheory.integrable_of_le_of_le hfAEMeasurable.aestronglyMeasurable
      (Filter.Eventually.of_forall hg0Le) (Filter.Eventually.of_forall hh0Le) hg0Int hh0Int
  have hIntLeUpper : (((∫ x, f x ∂ μ) : ℝ) : EReal) ≤ sInf upperSet := by
    refine le_sInf ?_
    intro I hI
    rcases hI with ⟨h, hhInt, hhLe, hIeq⟩
    have hReal : (∫ x, f x ∂ μ) ≤ ∫ x, h x ∂ μ :=
      MeasureTheory.integral_mono hfInt hhInt hhLe
    have hEReal : (((∫ x, f x ∂ μ) : ℝ) : EReal) ≤ (((∫ x, h x ∂ μ) : ℝ) : EReal) := by
      exact_mod_cast hReal
    simpa [hIeq] using hEReal
  have hLowerLeInt : sSup lowerSet ≤ (((∫ x, f x ∂ μ) : ℝ) : EReal) := by
    refine sSup_le ?_
    intro I hI
    rcases hI with ⟨g, hgInt, hgLe', hIeq⟩
    have hReal : (∫ x, g x ∂ μ) ≤ ∫ x, f x ∂ μ :=
      MeasureTheory.integral_mono hgInt hfInt hgLe'
    have hEReal : (((∫ x, g x ∂ μ) : ℝ) : EReal) ≤ (((∫ x, f x ∂ μ) : ℝ) : EReal) := by
      exact_mod_cast hReal
    simpa [hIeq] using hEReal
  have hIntEReal : (((∫ x, f x ∂ μ) : ℝ) : EReal) = (A : EReal) := by
    refine le_antisymm ?_ ?_
    · exact (hIntLeUpper.trans_eq hUpperSet)
    · exact (hLowerSet.symm ▸ hLowerLeInt)
  have hIntA : (∫ x, f x ∂ μ) = A := by
    exact_mod_cast hIntEReal
  exact ⟨hfInt, hIntA⟩

/-- Reflecting a measurable Euclidean domain through the origin preserves the integral of the corresponding reflected function on its subtype. -/
theorem integral_subtype_comap_neg
    {n : ℕ} (Ω : Set (Fin n → ℝ)) (hΩ : MeasurableSet Ω) (f : Ω → ℝ) :
    (∫ x : (fun x => -x) ⁻¹' Ω, f ⟨-x.1, x.2⟩ ∂
      (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)) =
      ∫ x : Ω, f x ∂ (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) := by
  classical
  let Ωneg : Set (Fin n → ℝ) := (fun x => -x) ⁻¹' Ω
  let F : (Fin n → ℝ) → ℝ := fun x => if hx : x ∈ Ω then f ⟨x, hx⟩ else 0
  have hΩneg : MeasurableSet Ωneg := by
    simpa [Ωneg] using hΩ.preimage measurable_neg
  have hMapNeg :
      (MeasureTheory.volume.restrict Ωneg).map Neg.neg =
        MeasureTheory.volume.restrict Ω := by
    calc
      (MeasureTheory.volume.restrict Ωneg).map Neg.neg =
          ((MeasureTheory.Measure.map Neg.neg
            (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))).restrict Ω) := by
            simpa [Ωneg] using
              (measurableEmbedding_neg.restrict_map
                (μ := (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)))
                (s := Ω)).symm
      _ = MeasureTheory.volume.restrict Ω := by
            simpa [MeasureTheory.Measure.map_neg_eq_self
              (μ := (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)))]
  have hLeftRepr :
      (∫ x : Ωneg, f ⟨-x.1, x.2⟩ ∂
          (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)) =
        ∫ x in Ωneg, F (-x) ∂ MeasureTheory.volume := by
    calc
      (∫ x : Ωneg, f ⟨-x.1, x.2⟩ ∂
          (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)) =
          ∫ x : Ωneg, F (-x.1) ∂
            (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall ?_)
            intro x
            cases x with
            | mk x hx =>
                have hxΩ : -x ∈ Ω := by
                  simpa [Ωneg] using hx
                change f ⟨-x, hxΩ⟩ = F (-x)
                simp [F, hxΩ]
      _ = ∫ x in Ωneg, F (-x) ∂ MeasureTheory.volume := by
            simpa using
              (MeasureTheory.integral_subtype_comap
                (μ := MeasureTheory.volume) hΩneg (fun x : Fin n → ℝ => F (-x)))
  have hRightRepr :
      (∫ x : Ω, f x ∂ (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)) =
        ∫ x in Ω, F x ∂ MeasureTheory.volume := by
    calc
      (∫ x : Ω, f x ∂ (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)) =
          ∫ x : Ω, F x.1 ∂ (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall ?_)
            intro x
            cases x with
            | mk x hx =>
                change f ⟨x, hx⟩ = F x
                simp [F, hx]
      _ = ∫ x in Ω, F x ∂ MeasureTheory.volume := by
            simpa using
              (MeasureTheory.integral_subtype_comap (μ := MeasureTheory.volume) hΩ F)
  have hSetIntegral :
      ∫ x in Ωneg, F (-x) ∂ MeasureTheory.volume = ∫ x in Ω, F x ∂ MeasureTheory.volume := by
    calc
      ∫ x in Ωneg, F (-x) ∂ MeasureTheory.volume =
          ∫ x, F (-x) ∂ (MeasureTheory.volume.restrict Ωneg) := rfl
      _ = ∫ y, F y ∂ (MeasureTheory.Measure.map Neg.neg (MeasureTheory.volume.restrict Ωneg)) := by
            exact (measurableEmbedding_neg.integral_map
              (μ := MeasureTheory.volume.restrict Ωneg) F).symm
      _ = ∫ y, F y ∂ (MeasureTheory.volume.restrict Ω) := by
            simpa [hMapNeg]
      _ = ∫ x in Ω, F x ∂ MeasureTheory.volume := rfl
  dsimp [Ωneg]
  calc
    (∫ x : (fun x => -x) ⁻¹' Ω, f ⟨-x.1, x.2⟩ ∂
        (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)) =
        ∫ x in Ωneg, F (-x) ∂ MeasureTheory.volume := hLeftRepr
    _ = ∫ x in Ω, F x ∂ MeasureTheory.volume := hSetIntegral
    _ = (∫ x : Ω, f x ∂ (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)) := by
          exact hRightRepr.symm

end MeasureTheory
