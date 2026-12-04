/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import ReasLib.Probability.Distributions.BetaGamma
import Mathlib.Tactic.FunProp

/-!
# Sums of independent Gamma variables

The sum of a nonempty finite family of independent unit-rate Gamma variables with
positive shape parameters again has unit rate, with shape equal to the sum of the
individual shapes. `hasLaw_sum_piGamma` states this for the coordinate sum under
the product measure. The two-variable case follows from the Beta–Gamma
factorization of the ratio and sum.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

/-- Splitting off the last coordinate of a product of positive-shape unit-rate Gamma laws
gives the prefix product followed by the last marginal. -/
private theorem mapPiGammaSplitLastEqProd {m : ℕ} (η : Fin (m + 1) → ℝ)
    (hη : ∀ i, 0 < η i) :
    ((Measure.pi fun i : Fin (m + 1) ↦ gammaMeasure (η i) 1).map
      (fun x ↦ ((fun i : Fin m ↦ x i.castSucc), x (Fin.last m)))) =
      (Measure.pi fun i : Fin m ↦ gammaMeasure (η i.castSucc) 1).prod
        (gammaMeasure (η (Fin.last m)) 1) := by
  let μ : Fin (m + 1) → Measure ℝ := fun i ↦ gammaMeasure (η i) 1
  let splitLast : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ :=
    fun x ↦ ((fun i : Fin m ↦ x i.castSucc), x (Fin.last m))
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ by
    dsimp [μ]
    exact isProbabilityMeasure_gammaMeasure (hη i) zero_lt_one
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  have hMapEq :
      (Measure.pi μ).map e =
        (μ (Fin.last m)).prod (Measure.pi fun i : Fin m ↦ μ ((Fin.last m).succAbove i)) :=
    (measurePreserving_piFinSuccAbove μ (Fin.last m)).map_eq
  have hSplitLast : splitLast = Prod.swap ∘ e := by
    funext x
    change ((fun i : Fin m ↦ x i.castSucc), x (Fin.last m)) =
      ((fun i : Fin m ↦ x ((Fin.last m).succAbove i)), x (Fin.last m))
    simp only [Fin.succAbove_last]
  have hswap_meas :
      Measurable (Prod.swap : ℝ × (Fin m → ℝ) → (Fin m → ℝ) × ℝ) := measurable_swap
  have he_meas : Measurable e := e.measurable
  -- Proof comment: factor through `piFinSuccAbove`, then swap the product factors into the
  -- desired order.
  calc
    ((Measure.pi fun i : Fin (m + 1) ↦ gammaMeasure (η i) 1).map splitLast)
        = (((Measure.pi μ).map e).map Prod.swap) := by
            rw [hSplitLast, Measure.map_map hswap_meas he_meas]
    _ = (((μ (Fin.last m)).prod (Measure.pi fun i : Fin m ↦ μ ((Fin.last m).succAbove i))).map
          Prod.swap) := by
            rw [hMapEq]
    _ = (Measure.pi fun i : Fin m ↦ μ ((Fin.last m).succAbove i)).prod (μ (Fin.last m)) := by
          rw [Measure.prod_swap]
    _ = (Measure.pi fun i : Fin m ↦ gammaMeasure (η i.castSucc) 1).prod
          (gammaMeasure (η (Fin.last m)) 1) := by
          simp [μ, Fin.succAbove_last]

/-- The sum of two independent unit-rate Gamma variables with positive shapes has the
unit-rate Gamma law with their summed shape. -/
private theorem hasLawSumGammaPair (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasLaw
      (fun p : ℝ × ℝ ↦ p.1 + p.2)
      (gammaMeasure (a + b) 1)
      ((gammaMeasure a 1).prod (gammaMeasure b 1)) := by
  let ratioSum : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 / (p.1 + p.2), p.1 + p.2)
  have hRatio :
      HasLaw ratioSum
        ((betaMeasure a b).prod (gammaMeasure (a + b) 1))
        ((gammaMeasure a 1).prod (gammaMeasure b 1)) := by
    refine ⟨by fun_prop, ?_⟩
    exact map_gammaPair_toRatioSum_eq_prod_beta_gamma a b ha hb
  exact (betaGammaProdSource_snd_hasLaw a b ha hb).comp hRatio

/-- The sum of a nonempty finite family of independent unit-rate Gamma variables with
positive shapes has the unit-rate Gamma law with shape equal to the sum of the shapes. -/
theorem hasLaw_sum_piGamma {m : ℕ} (η : Fin (m + 1) → ℝ) (hη : ∀ i, 0 < η i) :
    HasLaw
      (fun y : Fin (m + 1) → ℝ ↦ ∑ i, y i)
      (gammaMeasure (∑ i : Fin (m + 1), η i) 1)
      (Measure.pi fun i : Fin (m + 1) ↦ gammaMeasure (η i) 1) := by
  induction m with
  | zero =>
      have : ∀ i : Fin 1, IsProbabilityMeasure (gammaMeasure (η i) 1) := fun i ↦
        isProbabilityMeasure_gammaMeasure (hη i) zero_lt_one
      -- Proof comment: in dimension `1`, the total sum is evaluation at the unique coordinate.
      simpa using
        ((measurePreserving_eval (fun i : Fin 1 ↦ gammaMeasure (η i) 1) 0).hasLaw :
          HasLaw (Function.eval 0) (gammaMeasure (η 0) 1)
            (Measure.pi fun i : Fin 1 ↦ gammaMeasure (η i) 1))
  | succ m ih =>
      let ηPrefix : Fin (m + 1) → ℝ := fun i ↦ η i.castSucc
      let μPrefix : Measure (Fin (m + 1) → ℝ) :=
        Measure.pi fun i : Fin (m + 1) ↦ gammaMeasure (ηPrefix i) 1
      let μLast : Measure ℝ := gammaMeasure (η (Fin.last (m + 1))) 1
      let splitLast : (Fin (m + 2) → ℝ) → (Fin (m + 1) → ℝ) × ℝ :=
        fun y ↦ ((fun i : Fin (m + 1) ↦ y i.castSucc), y (Fin.last (m + 1)))
      let sumPair : (Fin (m + 1) → ℝ) × ℝ → ℝ := fun p ↦ (∑ i, p.1 i) + p.2
      have : ∀ i : Fin (m + 1), IsProbabilityMeasure (gammaMeasure (ηPrefix i) 1) := fun i ↦
        isProbabilityMeasure_gammaMeasure (hη i.castSucc) zero_lt_one
      have : IsProbabilityMeasure μPrefix := by
        dsimp [μPrefix]
        infer_instance
      have : IsProbabilityMeasure μLast := by
        exact isProbabilityMeasure_gammaMeasure (hη (Fin.last (m + 1))) zero_lt_one
      have hPrefix :
          HasLaw
            (fun y : Fin (m + 1) → ℝ ↦ ∑ i, y i)
            (gammaMeasure (∑ i : Fin (m + 1), ηPrefix i) 1)
            μPrefix :=
        ih ηPrefix (fun i ↦ hη i.castSucc)
      have hPrefixPos : 0 < ∑ i : Fin (m + 1), ηPrefix i :=
        Finset.sum_pos (fun i _ ↦ hη i.castSucc) Finset.univ_nonempty
      have hPairLaw :
          HasLaw
            (fun p : (Fin (m + 1) → ℝ) × ℝ ↦ ((∑ i, p.1 i), p.2))
            ((gammaMeasure (∑ i : Fin (m + 1), ηPrefix i) 1).prod μLast)
            (μPrefix.prod μLast) := by
        refine ⟨by fun_prop, ?_⟩
        -- Proof comment: the prefix total and the final coordinate are mapped independently from
        -- the product source.
        change Measure.map (Prod.map (fun y : Fin (m + 1) → ℝ ↦ ∑ i, y i) id)
          (μPrefix.prod μLast) = _
        rw [← Measure.map_prod_map μPrefix μLast
          (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_id,
          hPrefix.map_eq, Measure.map_id]
      have hAddLaw :
          HasLaw
            (fun p : ℝ × ℝ ↦ p.1 + p.2)
            (gammaMeasure ((∑ i : Fin (m + 1), ηPrefix i) + η (Fin.last (m + 1))) 1)
            ((gammaMeasure (∑ i : Fin (m + 1), ηPrefix i) 1).prod μLast) :=
        hasLawSumGammaPair
          (∑ i : Fin (m + 1), ηPrefix i)
          (η (Fin.last (m + 1)))
          hPrefixPos
          (hη (Fin.last (m + 1)))
      have hSumLaw :
          HasLaw
            sumPair
            (gammaMeasure ((∑ i : Fin (m + 1), ηPrefix i) + η (Fin.last (m + 1))) 1)
            (μPrefix.prod μLast) :=
        hAddLaw.comp hPairLaw
      have hSplit :
          HasLaw
            splitLast
            (μPrefix.prod μLast)
            (Measure.pi fun i : Fin (m + 2) ↦ gammaMeasure (η i) 1) := by
        refine ⟨by fun_prop, ?_⟩
        simpa [ηPrefix, μPrefix, μLast, splitLast] using
          mapPiGammaSplitLastEqProd (η := η) hη
      have hsum_eq :
          sumPair ∘ splitLast = (fun y : Fin (m + 2) → ℝ ↦ ∑ i, y i) := by
        -- Proof comment: splitting off the final coordinate and then re-adding it recovers the
        -- full finite sum.
        funext y
        simp [sumPair, splitLast, Fin.sum_univ_castSucc, add_comm, add_left_comm]
      have htotal_eq :
          (∑ i : Fin (m + 1), ηPrefix i) + η (Fin.last (m + 1)) =
            ∑ i : Fin (m + 2), η i := by
        simpa [ηPrefix] using
          (Fin.sum_univ_castSucc (f := fun i : Fin (m + 2) ↦ η i)).symm
      -- Proof comment: factor the source at the last coordinate, sum the prefix by induction,
      -- then combine the two Gamma factors by the pair-sum theorem.
      rw [← hsum_eq]
      rw [← htotal_eq]
      exact hSumLaw.comp hSplit

end ProbabilityTheory
