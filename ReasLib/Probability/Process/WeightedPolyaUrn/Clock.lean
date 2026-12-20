/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.WeightedPolyaUrn.ClockPath
public import ReasLib.Probability.Distributions.Exponential
public import ReasLib.MeasureTheory.Measure.InfinitePi
public import Mathlib.Probability.Independence.InfinitePi
import ReasLib.MeasureTheory.Measure.Pi
import ReasLib.MeasureTheory.Measure.Prod
import ReasLib.MeasureTheory.Integral.Countable
import Mathlib.Tactic.Linarith
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Exponential clocks for the weighted Pólya urn

The clock law is the product of independent exponential waiting-time laws,
one for each color and draw index, with rate given by the weight at that index.
The module identifies the laws of clock coordinates and finite families and
proves independence of the two color rows.

For positive rates with summable reciprocals, each color's total waiting time
is finite almost surely. The totals are independent and atomless, so they are
almost surely unequal. The color with the smaller total is then the only
color drawn from some index onward.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

namespace ProbabilityTheory.WeightedPolyaUrn

/-- The product law of the exponential-clock construction of the weighted Pólya urn with weight
sequence `w`. For each color and each `n`, the corresponding clock increment has law
`Exp (w n)` transported to the nonnegative waiting-time space, and all increments are independent.
-/
@[expose] noncomputable def clockLaw (w : ℕ → ℝ) : Measure ClockTrajectory :=
  Measure.infinitePi fun i : Bool × ℕ ↦ (expMeasure (w i.2)).map Real.toNNReal

/-- The exponential-clock law is a probability measure whenever every rate `w n` is positive. -/
theorem isProbabilityMeasure_clockLaw
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n) :
    IsProbabilityMeasure (clockLaw w) := by
  -- Local instance justification (proof-local temporary data): the infinite product requires probability certificates for each rate-dependent marginal.
  letI : ∀ i : Bool × ℕ, IsProbabilityMeasure ((expMeasure (w i.2)).map Real.toNNReal) :=
    fun i ↦ by
      exact @Measure.isProbabilityMeasure_map _ _ _ _ _
        (isProbabilityMeasure_expMeasure (hw i.2)) _ (measurable_real_toNNReal.aemeasurable)
  simpa [clockLaw] using
    (inferInstance :
      IsProbabilityMeasure
        (Measure.infinitePi fun i : Bool × ℕ ↦ (expMeasure (w i.2)).map Real.toNNReal))

/-- Pointwise positivity of the rates makes the exponential clock law a probability measure. -/
instance instIsProbabilityMeasureClockLaw (w : ℕ → ℝ) [h : Fact (∀ n : ℕ, 0 < w n)] :
    IsProbabilityMeasure (clockLaw w) :=
  isProbabilityMeasure_clockLaw w h.out

/-- Each coordinate projection of the product clock law has the
corresponding pushed-forward exponential law. -/
lemma clockCoordinate_hasLaw
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n) (color : Bool) (n : ℕ) :
    HasLaw
      (fun ω : ClockTrajectory ↦ ω (color, n))
      ((expMeasure (w n)).map Real.toNNReal)
      (clockLaw w) := by
  -- Local instance justification (proof-local temporary data): the infinite product requires probability certificates for each rate-dependent marginal.
  letI : ∀ i : Bool × ℕ, IsProbabilityMeasure ((expMeasure (w i.2)).map Real.toNNReal) :=
    fun i ↦ by
      exact @Measure.isProbabilityMeasure_map _ _ _ _ _
        (isProbabilityMeasure_expMeasure (hw i.2)) _ (measurable_real_toNNReal.aemeasurable)
  -- Proof comment: `measurePreserving_eval_infinitePi` identifies every coordinate of the product
  -- measure with its prescribed marginal law.
  simpa [clockLaw] using
    (MeasurePreserving.hasLaw
      (measurePreserving_eval_infinitePi
        (fun i : Bool × ℕ ↦ (expMeasure (w i.2)).map Real.toNNReal)
        (color, n)))

/-- After coercing back to `ℝ`, each coordinate clock increment has the
original exponential law with rate `w n`. -/
lemma clockCoordinateReal_hasLaw
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n) (color : Bool) (n : ℕ) :
    HasLaw
      (fun ω : ClockTrajectory ↦ (ω (color, n) : ℝ))
      (expMeasure (w n))
      (clockLaw w) := by
  have hcoe :
      HasLaw
        (fun x : NNReal ↦ (x : ℝ))
        (expMeasure (w n))
        ((expMeasure (w n)).map Real.toNNReal) := by
    have hroundtrip :
        (fun x : ℝ ↦ ((Real.toNNReal x : NNReal) : ℝ)) =ᵐ[expMeasure (w n)] fun x : ℝ ↦ x := by
      have hnonneg : ∀ᵐ x ∂ expMeasure (w n), 0 ≤ x :=
        ProbabilityTheory.HasLaw.ae_nonneg_of_expMeasure (HasLaw.id (μ := expMeasure (w n)))
      -- Proof comment: on the almost-sure support of an exponential law, coercing through
      -- `Real.toNNReal` and back to `ℝ` is just the identity.
      filter_upwards [hnonneg] with x hx
      simp [Real.toNNReal_of_nonneg hx]
    have hmap :
        Measure.map (fun x : NNReal ↦ (x : ℝ)) ((expMeasure (w n)).map Real.toNNReal) =
          expMeasure (w n) := by
      calc
        Measure.map (fun x : NNReal ↦ (x : ℝ)) ((expMeasure (w n)).map Real.toNNReal)
            = Measure.map (fun x : ℝ ↦ ((Real.toNNReal x : NNReal) : ℝ)) (expMeasure (w n)) := by
                exact
                  (AEMeasurable.map_map_of_aemeasurable
                    (μ := expMeasure (w n))
                    (f := Real.toNNReal)
                    (g := fun x : NNReal ↦ (x : ℝ))
                    measurable_coe_nnreal_real.aemeasurable
                    measurable_real_toNNReal.aemeasurable)
        _ = Measure.map (fun x : ℝ ↦ x) (expMeasure (w n)) := by
              exact Measure.map_congr hroundtrip
        _ = expMeasure (w n) := by simp
    -- Proof comment: the coordinate already has the pushed-forward exponential law on `NNReal`,
    -- and the previous map identity transports it back to the original law on `ℝ`.
    exact ⟨measurable_coe_nnreal_real.aemeasurable, hmap⟩
  exact HasLaw.comp hcoe (clockCoordinate_hasLaw w hw color n)

/-- Distinct real-valued clock coordinates are independent under the
product clock law. -/
lemma clockCoordinateReal_indep
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n) (i j : Bool × ℕ) (hij : i ≠ j) :
    IndepFun
      (fun ω : ClockTrajectory ↦ (ω i : ℝ))
      (fun ω : ClockTrajectory ↦ (ω j : ℝ))
      (clockLaw w) := by
  -- Local instance justification (proof-local temporary data): the infinite-product independence theorem needs the pushed-forward probability certificate for each coordinate.
  letI : ∀ p : Bool × ℕ, IsProbabilityMeasure ((expMeasure (w p.2)).map Real.toNNReal) :=
    fun p ↦ by
      exact @Measure.isProbabilityMeasure_map _ _ _ _ _
        (isProbabilityMeasure_expMeasure (hw p.2)) _ (measurable_real_toNNReal.aemeasurable)
  have hcoordIndep :
      iIndepFun
        (fun p : Bool × ℕ ↦ fun ω : ClockTrajectory ↦ ω p)
        (clockLaw w) := by
    -- Proof comment: the coordinate projections of an infinite product measure are independent.
    simpa [clockLaw] using
      (iIndepFun_infinitePi
        (P := fun p : Bool × ℕ ↦ (expMeasure (w p.2)).map Real.toNNReal)
        (X := fun _ x ↦ x)
        (fun _ ↦ measurable_id))
  have hrealIndep :
      iIndepFun
        (fun p : Bool × ℕ ↦ fun ω : ClockTrajectory ↦ (ω p : ℝ))
        (clockLaw w) := by
    -- Proof comment: coercing the nonnegative coordinates back to `ℝ` preserves independence.
    exact hcoordIndep.comp (fun _ ↦ fun x : NNReal ↦ (x : ℝ))
        (fun _ ↦ measurable_coe_nnreal_real)
  simpa using hrealIndep.indepFun hij

/-- Any two distinct real-valued clock coordinates have the product law
of their exponential marginals. -/
lemma clockCoordinateRealPair_hasLaw
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n) (i j : Bool × ℕ) (hij : i ≠ j) :
    HasLaw
      (fun ω : ClockTrajectory ↦ ((ω i : ℝ), (ω j : ℝ)))
      ((expMeasure (w i.2)).prod (expMeasure (w j.2)))
      (clockLaw w) := by
  -- Local instance justification (proof-local temporary data): the product-law argument uses the clock probability certificate obtained from the explicit positivity hypothesis.
  letI : IsProbabilityMeasure (clockLaw w) :=
    isProbabilityMeasure_clockLaw w hw
  have hi :
      HasLaw
        (fun ω : ClockTrajectory ↦ (ω i : ℝ))
        (expMeasure (w i.2))
        (clockLaw w) :=
    clockCoordinateReal_hasLaw w hw i.1 i.2
  have hj :
      HasLaw
        (fun ω : ClockTrajectory ↦ (ω j : ℝ))
        (expMeasure (w j.2))
        (clockLaw w) :=
    clockCoordinateReal_hasLaw w hw j.1 j.2
  have hIndep :
      IndepFun
        (fun ω : ClockTrajectory ↦ (ω i : ℝ))
        (fun ω : ClockTrajectory ↦ (ω j : ℝ))
        (clockLaw w) :=
    clockCoordinateReal_indep w hw i j hij
  -- Proof comment: combine the two marginal laws with the coordinate independence to identify the
  -- joint pushforward as the corresponding product law.
  refine ⟨hi.aemeasurable.prodMk hj.aemeasurable, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hi.aemeasurable hj.aemeasurable).mp hIndep,
    hi.map_eq, hj.map_eq]

/-- Any injective finite family of real-valued clock coordinates has the
product law of the corresponding exponential marginals. -/
lemma clockFiniteRealFamily_hasLaw_pi
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n) {k : ℕ}
    (f : Fin k → Bool × ℕ) (hf : Function.Injective f) :
    HasLaw
      (fun ω : ClockTrajectory ↦ fun i : Fin k ↦ (ω (f i) : ℝ))
      (Measure.pi fun i : Fin k ↦ expMeasure (w (f i).2))
      (clockLaw w) := by
  -- Local instance justification (proof-local temporary data): the product-law argument uses the clock probability certificate obtained from the explicit positivity hypothesis.
  letI : IsProbabilityMeasure (clockLaw w) :=
    isProbabilityMeasure_clockLaw w hw
  -- Local instance justification (proof-local temporary data): the infinite-product independence theorem needs the pushed-forward probability certificate for each coordinate.
  letI : ∀ p : Bool × ℕ, IsProbabilityMeasure ((expMeasure (w p.2)).map Real.toNNReal) :=
    fun p ↦ by
      exact @Measure.isProbabilityMeasure_map _ _ _ _ _
        (isProbabilityMeasure_expMeasure (hw p.2)) _ (measurable_real_toNNReal.aemeasurable)
  have hcoordIndep :
      iIndepFun
        (fun p : Bool × ℕ ↦ fun ω : ClockTrajectory ↦ (ω p : ℝ))
        (clockLaw w) := by
    have hcoordNNReal :
        iIndepFun
          (fun p : Bool × ℕ ↦ fun ω : ClockTrajectory ↦ ω p)
          (clockLaw w) := by
      -- Proof comment: the infinite product law makes the coordinate projections independent on
      -- the native `NNReal` clock space.
      simpa [clockLaw] using
        (iIndepFun_infinitePi
          (P := fun p : Bool × ℕ ↦ (expMeasure (w p.2)).map Real.toNNReal)
          (X := fun _ x ↦ x)
          (fun _ ↦ measurable_id))
    -- Proof comment: composing each coordinate with the coercion `NNReal → ℝ` keeps the finite
    -- family independent on the real-valued clock scale used by the race lemmas.
    exact hcoordNNReal.comp (fun _ ↦ fun x : NNReal ↦ (x : ℝ))
        (fun _ ↦ measurable_coe_nnreal_real)
  have hfamilyIndep :
      iIndepFun
        (fun i : Fin k ↦ fun ω : ClockTrajectory ↦ (ω (f i) : ℝ))
        (clockLaw w) := by
    exact hcoordIndep.precomp hf
  have hfamilyLaw :
      ∀ i : Fin k,
        HasLaw
          (fun ω : ClockTrajectory ↦ (ω (f i) : ℝ))
          (expMeasure (w (f i).2))
          (clockLaw w) := by
    intro i
    exact clockCoordinateReal_hasLaw w hw (f i).1 (f i).2
  -- Proof comment: finite independence identifies the joint pushforward with the product of the
  -- marginal exponential laws of the selected coordinates.
  refine ⟨AEMeasurable.of_eval fun i ↦ (hfamilyLaw i).aemeasurable, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hfamilyLaw i).aemeasurable).1 hfamilyIndep]
  congr 1
  funext i
  exact (hfamilyLaw i).map_eq

/-- An injective finite family of real-valued clock coordinates can be
split into its last two coordinates together with the preceding prefix, and the law factors as the
corresponding product of exponential marginals. -/
lemma clockFiniteRealFamily_lastTwoPrefix_hasLaw
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n) {k : ℕ}
    (f : Fin (k + 2) → Bool × ℕ) (hf : Function.Injective f) :
    HasLaw
      (fun ω : ClockTrajectory ↦
        ((ω (f (Fin.last (k + 1))) : ℝ),
          ((ω (f (Fin.castSucc (Fin.last k))) : ℝ),
            fun i : Fin k ↦ (ω (f i.castSucc.castSucc) : ℝ))))
      ((expMeasure (w (f (Fin.last (k + 1))).2)).prod
        ((expMeasure (w (f (Fin.castSucc (Fin.last k))).2)).prod
          (Measure.pi fun i : Fin k ↦ expMeasure (w (f i.castSucc.castSucc).2))))
      (clockLaw w) := by
  let tupleMap : ClockTrajectory → Fin (k + 2) → ℝ :=
    fun ω i ↦ (ω (f i) : ℝ)
  let splitMap : (Fin (k + 2) → ℝ) → ℝ × (ℝ × (Fin k → ℝ)) :=
    fun z ↦
      (z (Fin.last (k + 1)),
        (z (Fin.castSucc (Fin.last k)), fun i : Fin k ↦ z i.castSucc.castSucc))
  have htuple :
      HasLaw tupleMap (Measure.pi fun i : Fin (k + 2) ↦ expMeasure (w (f i).2))
        (clockLaw w) :=
    clockFiniteRealFamily_hasLaw_pi w hw f hf
  have hsplit :
      HasLaw splitMap
        ((expMeasure (w (f (Fin.last (k + 1))).2)).prod
          ((expMeasure (w (f (Fin.castSucc (Fin.last k))).2)).prod
            (Measure.pi fun i : Fin k ↦ expMeasure (w (f i.castSucc.castSucc).2))))
        (Measure.pi fun i : Fin (k + 2) ↦ expMeasure (w (f i).2)) := by
    -- Local instance justification (proof-local temporary data): the finite product law needs probability certificates for the selected exponential rates.
    letI : ∀ i : Fin (k + 2), IsProbabilityMeasure (expMeasure (w (f i).2)) :=
      fun i ↦ isProbabilityMeasure_expMeasure (hw (f i).2)
    refine ⟨?_, ?_⟩
    · exact
        ((measurable_pi_apply _).prodMk <|
          (measurable_pi_apply _).prodMk <|
            Measurable.of_eval fun i ↦ measurable_pi_apply _).aemeasurable
    · simpa using
        Measure.pi_map_lastTwoPrefix (μ := fun i : Fin (k + 2) ↦ expMeasure (w (f i).2))
  -- Proof comment: first identify the finite joint law of the selected coordinates, then apply
  -- the canonical two-step split of the last two coordinates.
  exact hsplit.comp htuple

/-- With positive rates, the finite clock law factors into the prefix law and the
product of the last and penultimate marginals, in that order. -/
lemma clockFiniteRealFamily_prefixHeads_hasLaw
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n) {k : ℕ}
    (f : Fin (k + 3) → Bool × ℕ) (hf : Function.Injective f) :
    HasLaw
      (fun ω : ClockTrajectory ↦
        ((fun i : Fin (k + 1) ↦ (ω (f i.castSucc.castSucc) : ℝ)),
          ((ω (f (Fin.last (k + 2))) : ℝ),
            (ω (f (Fin.castSucc (Fin.last (k + 1)))) : ℝ))))
      (((Measure.pi fun i : Fin (k + 1) ↦ expMeasure (w (f i.castSucc.castSucc).2)).prod
        ((expMeasure (w (f (Fin.last (k + 2))).2)).prod
          (expMeasure (w (f (Fin.castSucc (Fin.last (k + 1)))).2)))))
      (clockLaw w) := by
  let baseMap : ClockTrajectory → ℝ × (ℝ × (Fin (k + 1) → ℝ)) :=
    fun ω ↦
      ((ω (f (Fin.last (k + 2))) : ℝ),
        ((ω (f (Fin.castSucc (Fin.last (k + 1)))) : ℝ),
          fun i : Fin (k + 1) ↦ (ω (f i.castSucc.castSucc) : ℝ)))
  let rearrange : ℝ × (ℝ × (Fin (k + 1) → ℝ)) → (Fin (k + 1) → ℝ) × (ℝ × ℝ) :=
    fun z ↦ (z.2.2, (z.1, z.2.1))
  let νprefix : Measure (Fin (k + 1) → ℝ) :=
    Measure.pi fun i : Fin (k + 1) ↦ expMeasure (w (f i.castSucc.castSucc).2)
  let νlast : Measure ℝ := expMeasure (w (f (Fin.last (k + 2))).2)
  let νpenult : Measure ℝ := expMeasure (w (f (Fin.castSucc (Fin.last (k + 1)))).2)
  -- Local instance justification (proof-local temporary data): the reassociation argument needs a finite-measure certificate for its proof-defined last marginal.
  letI : IsProbabilityMeasure νlast := by
    dsimp [νlast]
    exact isProbabilityMeasure_expMeasure (hw _)
  -- Local instance justification (proof-local temporary data): the reassociation argument needs a finite-measure certificate for its proof-defined penultimate marginal.
  letI : IsProbabilityMeasure νpenult := by
    dsimp [νpenult]
    exact isProbabilityMeasure_expMeasure (hw _)
  -- Local instance justification (proof-local temporary data): the finite product law needs probability certificates for the selected exponential rates.
  letI : ∀ i : Fin (k + 1), IsProbabilityMeasure (expMeasure (w (f i.castSucc.castSucc).2)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (hw _)
  -- Local instance justification (proof-local temporary data): the reassociation argument needs a finite-measure certificate for its proof-defined prefix law.
  letI : IsProbabilityMeasure νprefix := by
    dsimp [νprefix]
    infer_instance
  have hbase :
      HasLaw baseMap
        (νlast.prod (νpenult.prod νprefix))
        (clockLaw w) := by
    simpa [baseMap, νprefix, νlast, νpenult] using
      clockFiniteRealFamily_lastTwoPrefix_hasLaw w hw f hf
  have hswap :
      HasLaw rearrange
        (νprefix.prod (νlast.prod νpenult))
        (νlast.prod (νpenult.prod νprefix)) := by
    refine ⟨?_, ?_⟩
    · -- Proof comment: the reassociation is the measurable composition of `prodAssoc.symm` with
      -- the outer `Prod.swap`.
      exact (measurable_snd.snd.prodMk
        (measurable_fst.prodMk measurable_snd.fst)).aemeasurable
    · have hrearrange :
          rearrange =
            Prod.swap ∘
              (MeasurableEquiv.prodAssoc.symm :
                ℝ × (ℝ × (Fin (k + 1) → ℝ)) ≃ᵐ
                  (ℝ × ℝ) × (Fin (k + 1) → ℝ)) := by
        funext z
        rfl
      -- Proof comment: first reassociate `(last, (penultimate, prefix))` to
      -- `((last, penultimate), prefix)`, then swap the outer pair to put the prefix first.
      calc
        Measure.map rearrange (νlast.prod (νpenult.prod νprefix))
            = Measure.map Prod.swap
                (Measure.map
                  (MeasurableEquiv.prodAssoc.symm :
                    ℝ × (ℝ × (Fin (k + 1) → ℝ)) ≃ᵐ
                      (ℝ × ℝ) × (Fin (k + 1) → ℝ))
                  (νlast.prod (νpenult.prod νprefix))) := by
                rw [Measure.map_map measurable_swap MeasurableEquiv.prodAssoc.symm.measurable]
                simp [hrearrange]
        _ = Measure.map Prod.swap ((νlast.prod νpenult).prod νprefix) := by
              rw [((measurePreserving_prodAssoc νlast νpenult νprefix).symm).map_eq]
        _ = νprefix.prod (νlast.prod νpenult) := by
              rw [Measure.prod_swap]
  -- Proof comment: compose the existing finite-coordinate split law with the canonical
  -- reassociation map to obtain the stable `prefix × (head × head)` transport interface.
  exact hswap.comp hbase

/-- Every fixed coordinate clock increment is almost surely strictly
positive under the exponential clock law. -/
lemma clockCoordinate_ae_pos
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n) (color : Bool) (n : ℕ) :
    ∀ᵐ ω ∂ clockLaw w, 0 < ω (color, n) := by
  have hcoord :
      HasLaw
        (fun ω : ClockTrajectory ↦ (ω (color, n) : ℝ))
        (expMeasure (w n))
        (clockLaw w) :=
    clockCoordinateReal_hasLaw w hw color n
  have hnonneg : ∀ᵐ ω ∂ clockLaw w, 0 ≤ (ω (color, n) : ℝ) :=
    ProbabilityTheory.HasLaw.ae_nonneg_of_expMeasure hcoord
  have hsingleton : expMeasure (w n) ({0} : Set ℝ) = 0 :=
    expMeasure_singleton_eq_zero (w n) 0
  have hne_zero_exp : ∀ᵐ x ∂ expMeasure (w n), x ≠ 0 := by
    rw [ae_iff]
    simpa using hsingleton
  have hne_zero : ∀ᵐ ω ∂ clockLaw w, (ω (color, n) : ℝ) ≠ 0 := by
    exact (hcoord.ae_iff (p := fun x : ℝ ↦ x ≠ 0) (by fun_prop)).2 hne_zero_exp
  -- Proof comment: positivity is the conjunction of the almost-sure nonnegativity and the fact
  -- that the exponential law has no atom at `0`.
  filter_upwards [hnonneg, hne_zero] with ω hω_nonneg hω_ne
  exact_mod_cast (lt_of_le_of_ne hω_nonneg (Ne.symm hω_ne))

/-- If `∑ 1 / w n` converges, then the total clock time of each color is
almost surely finite under the product exponential law. -/
lemma colorTotalTime_ae_lt_top
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n)
    (hsummable : Summable fun n : ℕ ↦ 1 / w n) (color : Bool) :
    ∀ᵐ ω ∂ clockLaw w, colorTotalTime color ω < ∞ := by
  let X : ℕ → ClockTrajectory → ℝ := fun n ω ↦ (ω (color, n) : ℝ)
  -- Local instance justification (proof-local temporary data): exponential integrability uses the clock probability certificate from the explicit rate inequalities.
  letI : IsProbabilityMeasure (clockLaw w) := isProbabilityMeasure_clockLaw w hw
  have hX_nonneg : ∀ n : ℕ, 0 ≤ᵐ[clockLaw w] X n := fun n ↦
    ProbabilityTheory.HasLaw.ae_nonneg_of_expMeasure (clockCoordinateReal_hasLaw w hw color n)
  have hX_int : ∀ n : ℕ, Integrable (X n) (clockLaw w) := fun n ↦
    ProbabilityTheory.HasLaw.integrable_of_expMeasure (clockCoordinateReal_hasLaw w hw color n)
  have h_meas :
      AEMeasurable (colorTotalTime color) (clockLaw w) := by
    -- Proof comment: the total time is the `ℝ≥0∞` series of the coordinate waiting times.
    have hmeas := AEMeasurable.tsum (L := SummationFilter.unconditional ℕ) fun n ↦
      (clockCoordinateReal_hasLaw w hw color n).aemeasurable.ennreal_ofReal
    simp only [ENNReal.ofReal_coe_nnreal] at hmeas
    exact hmeas
  have h_lintegral :
      ∫⁻ ω, colorTotalTime color ω ∂ clockLaw w =
        ∑' n : ℕ, ENNReal.ofReal (1 / w n) := by
    calc
      ∫⁻ ω, colorTotalTime color ω ∂ clockLaw w
          = ∑' n : ℕ, ENNReal.ofReal (∫ ω, X n ω ∂ clockLaw w) := by
              simpa only [colorTotalTime, X, ENNReal.ofReal_coe_nnreal] using
                lintegral_tsum_ofReal_eq_tsum_ofReal_integral hX_int hX_nonneg
      _ = ∑' n : ℕ, ENNReal.ofReal (1 / w n) := by
            congr with n
            rw [(clockCoordinateReal_hasLaw w hw color n).integral_eq]
            exact congrArg ENNReal.ofReal (integral_id_expMeasure (hw n))
  have h_ne_top :
      ∫⁻ ω, colorTotalTime color ω ∂ clockLaw w ≠ ∞ := by
    rw [h_lintegral]
    exact hsummable.tsum_ofReal_lt_top.ne
  -- Proof comment: finite lower integral forces almost-sure finiteness of the `ℝ≥0∞`-valued
  -- total-time series.
  exact ae_lt_top' h_meas h_ne_top

/-- After currying the pair-indexed clock family by color, the full real
clock family has the expected `Bool`-indexed product law of exponential rows. -/
lemma clockRealFamily_hasLaw_curry
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n) :
    HasLaw
      (fun ω : ClockTrajectory ↦ fun color : Bool ↦ fun n : ℕ ↦ (ω (color, n) : ℝ))
      (Measure.infinitePi
        (fun _ : Bool ↦ Measure.infinitePi fun n : ℕ ↦ expMeasure (w n)))
      (clockLaw w) := by
  -- Local instance justification (proof-local temporary data): the product-law argument uses the clock probability certificate obtained from the explicit positivity hypothesis.
  letI : IsProbabilityMeasure (clockLaw w) :=
    isProbabilityMeasure_clockLaw w hw
  -- Local instance justification (proof-local temporary data): the product-law argument needs a family of marginal probability certificates from the explicit rate inequalities.
  letI : ∀ n : ℕ, IsProbabilityMeasure (expMeasure (w n)) := fun n ↦
    isProbabilityMeasure_expMeasure (hw n)
  -- Local instance justification (proof-local temporary data): the infinite-product independence theorem needs the pushed-forward probability certificate for each coordinate.
  letI : ∀ p : Bool × ℕ, IsProbabilityMeasure ((expMeasure (w p.2)).map Real.toNNReal) :=
    fun p ↦ Measure.isProbabilityMeasure_map (by fun_prop)
  have hcoordIndep :
      iIndepFun
        (fun p : Bool × ℕ ↦ fun ω : ClockTrajectory ↦ ω p)
        (clockLaw w) := by
    -- Proof comment: the clock law is an infinite product, so its coordinate projections are
    -- independent.
    simpa [clockLaw] using
      (iIndepFun_infinitePi
        (P := fun p : Bool × ℕ ↦ (expMeasure (w p.2)).map Real.toNNReal)
        (X := fun _ x ↦ x)
        (fun _ ↦ measurable_id))
  have hrealIndep :
      iIndepFun
        (fun p : Bool × ℕ ↦ fun ω : ClockTrajectory ↦ (ω p : ℝ))
        (clockLaw w) := by
    -- Proof comment: measurable coordinatewise coercion from `NNReal` to `ℝ` preserves
    -- independence.
    exact hcoordIndep.comp (fun _ ↦ fun x : NNReal ↦ (x : ℝ))
        (fun _ ↦ measurable_coe_nnreal_real)
  have hpair :
      HasLaw
        (fun ω : ClockTrajectory ↦ fun p : Bool × ℕ ↦ (ω p : ℝ))
        (Measure.infinitePi fun p : Bool × ℕ ↦ expMeasure (w p.2))
        (clockLaw w) := by
    refine ⟨aemeasurable_pi_iff.2 (fun p ↦
      (clockCoordinateReal_hasLaw w hw p.1 p.2).aemeasurable), ?_⟩
    -- Proof comment: first identify the pair-indexed family law with the infinite product of its
    -- exponential coordinate marginals.
    calc
      Measure.map (fun ω : ClockTrajectory ↦ fun p : Bool × ℕ ↦ (ω p : ℝ))
          (clockLaw w)
          =
            Measure.infinitePi
              (fun p : Bool × ℕ ↦
                Measure.map
                  (fun ω : ClockTrajectory ↦ (ω p : ℝ))
                  (clockLaw w)) := by
            exact
              (iIndepFun_iff_map_fun_eq_infinitePi_map₀'
                (P := clockLaw w)
                (X := fun p : Bool × ℕ ↦
                  fun ω : ClockTrajectory ↦ (ω p : ℝ))
                (fun p ↦
                  (clockCoordinateReal_hasLaw w hw p.1 p.2).aemeasurable)).1
                hrealIndep
      _ = Measure.infinitePi fun p : Bool × ℕ ↦ expMeasure (w p.2) := by
            congr 1
            funext p
            exact (clockCoordinateReal_hasLaw w hw p.1 p.2).map_eq
  have hcurry :
      HasLaw
        (MeasurableEquiv.curry Bool ℕ ℝ)
        (Measure.infinitePi
          (fun color : Bool ↦ Measure.infinitePi fun n : ℕ ↦ expMeasure (w n)))
        (Measure.infinitePi fun p : Bool × ℕ ↦ expMeasure (w p.2)) := by
    refine ⟨(MeasurableEquiv.curry Bool ℕ ℝ).measurable.aemeasurable, ?_⟩
    -- Proof comment: then curry the pair-indexed product law into independent color rows.
    simpa using
      (Measure.infinitePi_map_curry (μ := fun (_ : Bool) (n : ℕ) ↦ expMeasure (w n)))
  -- Proof comment: composing the pair law with the measurable curry equivalence produces the row
  -- family law needed for the final theorem.
  exact hcurry.comp hpair

/-- The black and red real-valued clock rows are independent under the
curried product law of the exponential embedding. -/
lemma clockRowFamily_iIndep
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n) :
    iIndepFun
      (fun color : Bool ↦
        fun ω : ClockTrajectory ↦ fun n : ℕ ↦ (ω (color, n) : ℝ))
      (clockLaw w) := by
  -- Local instance justification (proof-local temporary data): the product-law argument uses the clock probability certificate obtained from the explicit positivity hypothesis.
  letI : IsProbabilityMeasure (clockLaw w) :=
    isProbabilityMeasure_clockLaw w hw
  -- Local instance justification (proof-local temporary data): the product-law argument needs a family of marginal probability certificates from the explicit rate inequalities.
  letI : ∀ n : ℕ, IsProbabilityMeasure (expMeasure (w n)) := fun n ↦
    isProbabilityMeasure_expMeasure (hw n)
  have hfamily := clockRealFamily_hasLaw_curry w hw
  have hrow :
      ∀ color : Bool,
        HasLaw
          (fun ω : ClockTrajectory ↦ fun n : ℕ ↦ (ω (color, n) : ℝ))
          (Measure.infinitePi fun n : ℕ ↦ expMeasure (w n))
          (clockLaw w) := by
    intro color
    have heval :
        HasLaw
          (Function.eval color)
          (Measure.infinitePi fun n : ℕ ↦ expMeasure (w n))
          (Measure.infinitePi
            (fun color : Bool ↦ Measure.infinitePi fun n : ℕ ↦ expMeasure (w n))) := by
      exact
        (measurePreserving_eval_infinitePi
          (fun color : Bool ↦ Measure.infinitePi fun n : ℕ ↦ expMeasure (w n)) color).hasLaw
    -- Proof comment: evaluate the joint row-family law at a fixed color to recover that row's
    -- marginal.
    exact heval.comp hfamily
  -- Proof comment: compare the joint row-family law with the infinite product of its row
  -- marginals to recover rowwise independence.
  refine
    (iIndepFun_iff_map_fun_eq_infinitePi_map₀'
      (P := clockLaw w)
      (X := fun color : Bool ↦
        fun ω : ClockTrajectory ↦ fun n : ℕ ↦ (ω (color, n) : ℝ))
      (fun color ↦ (hrow color).aemeasurable)).2 ?_
  calc
    Measure.map
        (fun ω : ClockTrajectory ↦
          fun color : Bool ↦ fun n : ℕ ↦ (ω (color, n) : ℝ))
        (clockLaw w)
        =
          Measure.infinitePi
            (fun color : Bool ↦ Measure.infinitePi fun n : ℕ ↦ expMeasure (w n)) :=
      hfamily.map_eq
    _ =
        Measure.infinitePi
          (fun color : Bool ↦
            Measure.map
              (fun ω : ClockTrajectory ↦ fun n : ℕ ↦ (ω (color, n) : ℝ))
              (clockLaw w)) := by
          congr 1
          funext color
          symm
          exact (hrow color).map_eq

/-- The real-valued total time of one color row, obtained by summing the `ENNReal.ofReal`
images of its entries and applying `ENNReal.toReal` to the result. -/
@[expose] def rowTotalTimeToReal (x : ℕ → ℝ) : ℝ :=
  ENNReal.toReal (∑' n : ℕ, ENNReal.ofReal (x n))

/-- The real-valued row total-time functional is measurable on the
product row space. -/
lemma measurable_rowTotalTimeToReal :
    Measurable (rowTotalTimeToReal : (ℕ → ℝ) → ℝ) := by
  -- Proof comment: the row total time is the composition of the measurable nonnegative series map
  -- with `ENNReal.toReal`.
  refine ENNReal.measurable_toReal.comp ?_
  exact Measurable.tsum fun n ↦ (measurable_pi_apply n).ennreal_ofReal

/-- If the head is nonnegative and the shifted tail sum is finite, the real row total
is the head plus the shifted tail total. -/
lemma rowTotalTimeToReal_cons
    (x : ℕ → ℝ)
    (hhead : 0 ≤ x 0)
    (htail : (∑' n : ℕ, ENNReal.ofReal (x (n + 1))) < ∞) :
    rowTotalTimeToReal x =
      x 0 + rowTotalTimeToReal (fun n : ℕ ↦ x (n + 1)) := by
  have hsplit :
      ∑' n : ℕ, ENNReal.ofReal (x n) =
        ENNReal.ofReal (x 0) + ∑' n : ℕ, ENNReal.ofReal (x (n + 1)) := by
    -- Proof comment: split the nonnegative series into its initial term and the shifted tail.
    simpa using (tsum_eq_zero_add' (f := fun n : ℕ ↦ ENNReal.ofReal (x n)) ENNReal.summable)
  -- Proof comment: after the deterministic series split, `ENNReal.toReal_add` turns the total
  -- time into the head coordinate plus the tail total.
  rw [rowTotalTimeToReal, hsplit, ENNReal.toReal_add (by simp) htail.ne,
    ENNReal.toReal_ofReal hhead]
  simp [rowTotalTimeToReal]

/-- For a fixed color, the full real-valued clock row has the expected
independent product law of exponentials. -/
lemma colorRow_hasLaw
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n) (color : Bool) :
    HasLaw
      (fun ω : ClockTrajectory ↦ fun n : ℕ ↦ (ω (color, n) : ℝ))
      (Measure.infinitePi fun n : ℕ ↦ expMeasure (w n))
      (clockLaw w) := by
  -- Local instance justification (proof-local temporary data): the product-law argument uses the clock probability certificate obtained from the explicit positivity hypothesis.
  letI : IsProbabilityMeasure (clockLaw w) :=
    isProbabilityMeasure_clockLaw w hw
  -- Local instance justification (proof-local temporary data): the product-law argument needs a family of marginal probability certificates from the explicit rate inequalities.
  letI : ∀ n : ℕ, IsProbabilityMeasure (expMeasure (w n)) := fun n ↦
    isProbabilityMeasure_expMeasure (hw n)
  have hfamily := clockRealFamily_hasLaw_curry w hw
  have heval :
      HasLaw
        (Function.eval color)
        (Measure.infinitePi fun n : ℕ ↦ expMeasure (w n))
        (Measure.infinitePi
          (fun color : Bool ↦ Measure.infinitePi fun n : ℕ ↦ expMeasure (w n))) := by
    -- Proof comment: evaluating the `Bool`-indexed row family at one fixed color returns the
    -- corresponding row marginal of the product law.
    exact
      (measurePreserving_eval_infinitePi
        (fun color : Bool ↦ Measure.infinitePi fun n : ℕ ↦ expMeasure (w n)) color).hasLaw
  -- Proof comment: compose the curried family law with evaluation at `color` to recover the law
  -- of that single exponential row.
  exact heval.comp hfamily

/-- Under the shifted exponential row product law, the shifted row
total clock time is almost surely finite when `∑ n, 1 / w n` converges. -/
private lemma shiftedRowTotal_ae_lt_top
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n)
    (hsummable : Summable fun n : ℕ ↦ 1 / w n) :
    ∀ᵐ y ∂ Measure.infinitePi fun n : ℕ ↦ expMeasure (w (n + 1)),
      (∑' n : ℕ, ENNReal.ofReal (y n)) < ∞ := by
  let wShift : ℕ → ℝ := fun n : ℕ ↦ w (n + 1)
  have hsummableShift : Summable fun n : ℕ ↦ 1 / wShift n := by
    exact hsummable.comp_injective Nat.succ_injective
  have hrowLaw :
      HasLaw
        (fun ω : ClockTrajectory ↦ fun n : ℕ ↦ (ω (true, n) : ℝ))
        (Measure.infinitePi fun n : ℕ ↦ expMeasure (wShift n))
        (clockLaw wShift) :=
    colorRow_hasLaw wShift (fun n ↦ hw (n + 1)) true
  have hfiniteSource :
      ∀ᵐ ω ∂ clockLaw wShift, colorTotalTime true ω < ∞ :=
    colorTotalTime_ae_lt_top wShift (fun n ↦ hw (n + 1)) hsummableShift true
  have htailMeas :
      Measurable (fun y : ℕ → ℝ ↦ (∑' n : ℕ, ENNReal.ofReal (y n)) < ∞) := by
    have hsumMeas :
        Measurable (fun y : ℕ → ℝ ↦ ∑' n : ℕ, ENNReal.ofReal (y n)) := by
      exact Measurable.tsum fun n ↦ (measurable_pi_apply n).ennreal_ofReal
    simpa using hsumMeas.lt measurable_const
  -- Proof comment: transport the already-proved almost-sure finiteness of one color total time
  -- through the shifted row law.
  exact
    (hrowLaw.ae_iff
      (p := fun y : ℕ → ℝ ↦ (∑' n : ℕ, ENNReal.ofReal (y n)) < ∞) htailMeas).1 <|
      by
        simpa [wShift, colorTotalTime] using hfiniteSource

/-- The real total-time observable of one color is measurable. -/
lemma measurable_colorTotalTime_toReal (color : Bool) :
    Measurable
      (fun ω : ClockTrajectory ↦
        ENNReal.toReal (colorTotalTime color ω)) := by
  -- Proof comment: the color total time is an `ℝ≥0∞` series of measurable coordinates, followed
  -- by `ENNReal.toReal`.
  refine ENNReal.measurable_toReal.comp ?_
  exact
    (Measurable.tsum fun n ↦ (measurable_pi_apply (color, n)).coe_nnreal_ennreal)

/-- After selecting one color row, the first coordinate and the shifted
tail row have the product law of an exponential head and an independent exponential tail family. -/
lemma colorRowHeadTail_map_eq_prod
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n) (color : Bool) :
    Measure.map
      (fun ω : ClockTrajectory ↦
        ((ω (color, 0) : ℝ), fun n : ℕ ↦ (ω (color, n + 1) : ℝ)))
      (clockLaw w) =
        (expMeasure (w 0)).prod (Measure.infinitePi fun n : ℕ ↦ expMeasure (w (n + 1))) := by
  let row : ClockTrajectory → (ℕ → ℝ) :=
    fun ω n ↦ (ω (color, n) : ℝ)
  have hrowMeas : Measurable row := by
    refine Measurable.of_eval fun n ↦ ?_
    exact measurable_coe_nnreal_real.comp (measurable_pi_apply (color, n))
  have hsplit :
      (fun ω : ClockTrajectory ↦
        ((ω (color, 0) : ℝ), fun n : ℕ ↦ (ω (color, n + 1) : ℝ))) =
        MeasurableEquiv.natHeadTail.symm ∘ row := by
    -- Proof comment: the concrete head/tail split is exactly the inverse row equivalence applied
    -- to the selected color row.
    funext ω
    rfl
  -- Proof comment: first transport to the canonical one-color row law, then apply the already
  -- proved row head/tail factorization.
  calc
    Measure.map
        (fun ω : ClockTrajectory ↦
          ((ω (color, 0) : ℝ), fun n : ℕ ↦ (ω (color, n + 1) : ℝ)))
        (clockLaw w)
        =
      Measure.map MeasurableEquiv.natHeadTail.symm (Measure.map row (clockLaw w)) := by
          rw [hsplit, Measure.map_map MeasurableEquiv.natHeadTail.symm.measurable hrowMeas]
    _ = Measure.map MeasurableEquiv.natHeadTail.symm
          (Measure.infinitePi fun n : ℕ ↦ expMeasure (w n)) := by
            rw [(colorRow_hasLaw w hw color).map_eq]
    _ = (expMeasure (w 0)).prod (Measure.infinitePi fun n : ℕ ↦ expMeasure (w (n + 1))) := by
          -- Local instance justification (proof-local temporary data): the split uses
          -- the probability certificates of the rate-dependent exponential marginals.
          -- Local instance justification (proof-local temporary data): the product-law argument needs a family of marginal probability certificates from the explicit rate inequalities.
          letI : ∀ n : ℕ, IsProbabilityMeasure (expMeasure (w n)) := fun n ↦
            isProbabilityMeasure_expMeasure (hw n)
          exact Measure.infinitePi_map_natHeadTail (fun n ↦ expMeasure (w n))

/-- The real-valued total time of one fixed color has no atoms under the
exponential-clock law when `∑ 1 / w n` converges. -/
lemma colorTotalTime_toReal_singleton_eq_zero
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n)
    (hsummable : Summable fun n : ℕ ↦ 1 / w n)
    (color : Bool) (t : ℝ) :
    Measure.map
      (fun ω : ClockTrajectory ↦ ENNReal.toReal (colorTotalTime color ω))
      (clockLaw w) {t} = 0 := by
  let νTail : Measure (ℕ → ℝ) := Measure.infinitePi fun n : ℕ ↦ expMeasure (w (n + 1))
  let ν : Measure (ℝ × (ℕ → ℝ)) := (expMeasure (w 0)).prod νTail
  let split : ClockTrajectory → ℝ × (ℕ → ℝ) := fun ω ↦
    ((ω (color, 0) : ℝ), fun n : ℕ ↦ (ω (color, n + 1) : ℝ))
  let totalOnPair : ℝ × (ℕ → ℝ) → ℝ := fun p ↦
    rowTotalTimeToReal (MeasurableEquiv.natHeadTail p)
  let tailFinite : Set (ℕ → ℝ) := {y | (∑' n : ℕ, ENNReal.ofReal (y n)) < ∞}
  let good : Set (ℝ × (ℕ → ℝ)) := {p | 0 ≤ p.1 ∧ p.2 ∈ tailFinite}
  let graph : Set (ℝ × (ℕ → ℝ)) := {p | p.1 = t - rowTotalTimeToReal p.2}
  have hsplitMeas : Measurable split := by
    refine (measurable_coe_nnreal_real.comp (measurable_pi_apply (color, 0))).prodMk ?_
    refine Measurable.of_eval fun n ↦ ?_
    exact measurable_coe_nnreal_real.comp (measurable_pi_apply (color, n + 1))
  have htotalOnPairMeas : Measurable totalOnPair := by
    exact measurable_rowTotalTimeToReal.comp MeasurableEquiv.natHeadTail.measurable
  have htailFiniteMeas : MeasurableSet tailFinite := by
    have hsumMeas :
        Measurable (fun y : ℕ → ℝ ↦ ∑' n : ℕ, ENNReal.ofReal (y n)) := by
      exact Measurable.tsum fun n ↦ (measurable_pi_apply n).ennreal_ofReal
    exact
      (measurableSet_Iio : MeasurableSet (Set.Iio (∞ : ℝ≥0∞))).preimage hsumMeas
  -- Local instance justification (proof-local temporary data): the rectangle-product formula needs a finite-measure certificate for the exponential head at the supplied rate.
  letI : IsProbabilityMeasure (expMeasure (w 0)) := isProbabilityMeasure_expMeasure (hw 0)
  -- Local instance justification (proof-local temporary data): the product-law argument needs a family of marginal probability certificates from the explicit rate inequalities.
  letI : ∀ n : ℕ, IsProbabilityMeasure (expMeasure (w (n + 1))) := fun n ↦
    isProbabilityMeasure_expMeasure (hw (n + 1))
  -- Local instance justification (proof-local temporary data): the rectangle-product formula needs a finite-measure certificate for the proof-defined shifted product.
  letI : IsProbabilityMeasure νTail := by
    dsimp [νTail]
    infer_instance
  have htailFiniteAe : ∀ᵐ y ∂ νTail, y ∈ tailFinite := by
    simpa [νTail, tailFinite] using shiftedRowTotal_ae_lt_top w hw hsummable
  have htailBadZero : ν ((Set.univ : Set ℝ) ×ˢ tailFiniteᶜ) = 0 := by
    have htailBad : νTail (tailFiniteᶜ) = 0 := by
      rw [ae_iff] at htailFiniteAe
      exact htailFiniteAe
    rw [Measure.prod_prod, htailBad]
    simp
  have hheadNonnegAe : ∀ᵐ x ∂ expMeasure (w 0), 0 ≤ x :=
    ProbabilityTheory.HasLaw.ae_nonneg_of_expMeasure (HasLaw.id (μ := expMeasure (w 0)))
  have hheadBadZero : ν {p : ℝ × (ℕ → ℝ) | p.1 < 0} = 0 := by
    have hheadBad : expMeasure (w 0) {x : ℝ | x < 0} = 0 := by
      rw [ae_iff] at hheadNonnegAe
      simpa [not_le] using hheadNonnegAe
    have hstrip :
        {p : ℝ × (ℕ → ℝ) | p.1 < 0} = ({x : ℝ | x < 0} ×ˢ (Set.univ : Set (ℕ → ℝ))) := by
      ext p
      simp
    rw [hstrip, Measure.prod_prod, hheadBad]
    simp
  have hgoodCompl :
      goodᶜ = {p : ℝ × (ℕ → ℝ) | p.1 < 0} ∪ ((Set.univ : Set ℝ) ×ˢ tailFiniteᶜ) := by
    ext p
    by_cases hhead : 0 ≤ p.1
    · simp [good, tailFinite, hhead]
    · have hlt : p.1 < 0 := lt_of_not_ge hhead
      simp [good, tailFinite, hhead, hlt]
  have hgoodBadZero : ν goodᶜ = 0 := by
    rw [hgoodCompl]
    exact measure_union_null hheadBadZero htailBadZero
  have hgraphZero : ν graph = 0 := by
    -- Proof comment: under the product law, the singleton fiber is contained in a measurable
    -- graph over the tail row, and the atomless first marginal kills that graph.
    simpa [ν, graph] using
      (Measure.prod_graph_eq_zero_of_nullSingleton_fst
        (μ := expMeasure (w 0)) (ν := νTail)
        (g := fun y : ℕ → ℝ ↦ t - rowTotalTimeToReal y)
        (measurable_const.sub measurable_rowTotalTimeToReal))
  have hpreimageSubset :
      totalOnPair ⁻¹' {t} ⊆ goodᶜ ∪ graph := by
    intro p hp
    by_cases hgood : p ∈ good
    · right
      rcases hgood with ⟨hhead, htail⟩
      have hsplitTotal :
          totalOnPair p = p.1 + rowTotalTimeToReal p.2 := by
        -- Proof comment: on the full-measure good set, the row total splits into the head
        -- coordinate plus the shifted tail total.
        simpa [totalOnPair, MeasurableEquiv.natHeadTail] using
          (rowTotalTimeToReal_cons (x := MeasurableEquiv.natHeadTail p) hhead
            (by simpa [MeasurableEquiv.natHeadTail, tailFinite] using htail))
      have hpEq : totalOnPair p = t := by simpa using hp
      have hgraphEq : p.1 = t - rowTotalTimeToReal p.2 := by
        linarith [hsplitTotal, hpEq]
      simpa [graph] using hgraphEq
    · left
      simpa [good] using hgood
  have hpreimageZero : ν (totalOnPair ⁻¹' {t}) = 0 := by
    refine le_antisymm ?_ bot_le
    calc
      ν (totalOnPair ⁻¹' {t}) ≤ ν (goodᶜ ∪ graph) := measure_mono hpreimageSubset
      _ ≤ ν goodᶜ + ν graph := measure_union_le _ _
      _ = 0 := by rw [hgoodBadZero, hgraphZero, zero_add]
  have hcomp :
      (fun ω : ClockTrajectory ↦ ENNReal.toReal (colorTotalTime color ω)) =
        totalOnPair ∘ split := by
    -- Proof comment: the concrete color total time factors through the head/tail split as the row
    -- total-time functional on the reconstructed row.
    funext ω
    have hrow :
        MeasurableEquiv.natHeadTail (split ω) = fun n : ℕ ↦ (ω (color, n) : ℝ) := by
      funext n
      cases n <;> rfl
    simp [totalOnPair, split, colorTotalTime, rowTotalTimeToReal, hrow]
  calc
    Measure.map
        (fun ω : ClockTrajectory ↦ ENNReal.toReal (colorTotalTime color ω))
        (clockLaw w) {t}
        =
      Measure.map totalOnPair (Measure.map split (clockLaw w)) {t} := by
          rw [hcomp, Measure.map_map htotalOnPairMeas hsplitMeas]
    _ = Measure.map totalOnPair ν {t} := by
          rw [colorRowHeadTail_map_eq_prod w hw color]
    _ = ν (totalOnPair ⁻¹' {t}) := by
          rw [Measure.map_apply (μ := ν) htotalOnPairMeas (measurableSet_singleton t)]
    _ = 0 := hpreimageZero

/-- After currying the clock family by color, composing each row with
the row total-time functional yields independent black and red total clock times in `ℝ`. -/
lemma blackRedTotalTime_toReal_indep
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n) :
    IndepFun
      (fun ω : ClockTrajectory ↦ ENNReal.toReal (blackTotalTime ω))
      (fun ω : ClockTrajectory ↦ ENNReal.toReal (redTotalTime ω))
      (clockLaw w) := by
  have hrows := clockRowFamily_iIndep w hw
  have hrowIndep :
      IndepFun
        (fun ω : ClockTrajectory ↦ fun n : ℕ ↦ (ω (true, n) : ℝ))
        (fun ω : ClockTrajectory ↦ fun n : ℕ ↦ (ω (false, n) : ℝ))
        (clockLaw w) :=
    hrows.indepFun (show true ≠ false by decide)
  have hcomp :
      IndepFun
        (fun ω : ClockTrajectory ↦
          rowTotalTimeToReal (fun n : ℕ ↦ (ω (true, n) : ℝ)))
        (fun ω : ClockTrajectory ↦
          rowTotalTimeToReal (fun n : ℕ ↦ (ω (false, n) : ℝ)))
        (clockLaw w) :=
    hrowIndep.comp measurable_rowTotalTimeToReal
      measurable_rowTotalTimeToReal
  have hblackEq :
      (fun ω : ClockTrajectory ↦
        rowTotalTimeToReal (fun n : ℕ ↦ (ω (true, n) : ℝ))) =ᵐ[clockLaw w]
        fun ω : ClockTrajectory ↦ ENNReal.toReal (blackTotalTime ω) := by
    -- Proof comment: on `NNReal` coordinates, the row-level `ofReal` spelling is definitionally
    -- the same as the original black total time.
    filter_upwards with ω
    simp [rowTotalTimeToReal, blackTotalTime, colorTotalTime]
  have hredEq :
      (fun ω : ClockTrajectory ↦
        rowTotalTimeToReal (fun n : ℕ ↦ (ω (false, n) : ℝ))) =ᵐ[clockLaw w]
        fun ω : ClockTrajectory ↦ ENNReal.toReal (redTotalTime ω) := by
    -- Proof comment: the same pointwise identification holds for the red row.
    filter_upwards with ω
    simp [rowTotalTimeToReal, redTotalTime, colorTotalTime]
  -- Proof comment: measurable postcomposition of the independent black and red rows by the same
  -- total-time functional preserves independence.
  exact hcomp.congr hblackEq hredEq

/-- The black and red total clock times are almost surely unequal under
the exponential-clock law. -/
lemma totalTimes_equal_zero_measure
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n)
    (hsummable : Summable fun n : ℕ ↦ 1 / w n) :
    clockLaw w {ω | blackTotalTime ω = redTotalTime ω} = 0 := by
  -- Local instance justification (proof-local temporary data): the product-law argument uses the clock probability certificate obtained from the explicit positivity hypothesis.
  letI : IsProbabilityMeasure (clockLaw w) :=
    isProbabilityMeasure_clockLaw w hw
  let f : ClockTrajectory → ℝ :=
    fun ω ↦ ENNReal.toReal (blackTotalTime ω)
  let g : ClockTrajectory → ℝ :=
    fun ω ↦ ENNReal.toReal (redTotalTime ω)
  let μBlack : Measure ℝ := Measure.map f (clockLaw w)
  let μRed : Measure ℝ := Measure.map g (clockLaw w)
  have hpair :
      Measure.map (fun ω : ClockTrajectory ↦ (f ω, g ω)) (clockLaw w) =
        μBlack.prod μRed := by
    -- Proof comment: the already-proved independence of the two real total-time observables turns
    -- their joint law into the product of the two marginals.
    exact
      (indepFun_iff_map_prod_eq_prod_map_map
        (by
          simpa [f] using
            (measurable_colorTotalTime_toReal true).aemeasurable)
        (by
          simpa [g] using
            (measurable_colorTotalTime_toReal false).aemeasurable)).1
        (blackRedTotalTime_toReal_indep w hw)
  -- Local instance justification (proof-local temporary data): μBlack is defined only in this proof, and its singleton-zero law supplies the product-graph lemma's atomlessness hypothesis.
  haveI : NullSingletonClass μBlack := by
    refine ⟨fun t ↦ ?_⟩
    -- Proof comment: the black real total-time law has no singleton atoms by the one-color
    -- singleton-zero lemma.
    simpa [μBlack, f] using
      colorTotalTime_toReal_singleton_eq_zero w hw hsummable true t
  have hdiagReal :
      Measure.map (fun ω : ClockTrajectory ↦ (f ω, g ω)) (clockLaw w)
        {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    -- Proof comment: an atomless first marginal kills the diagonal graph in the product of the
    -- two real total-time laws.
    rw [hpair]
    simpa using
      (Measure.prod_graph_eq_zero_of_nullSingleton_fst (μ := μBlack) (ν := μRed)
        (g := fun x : ℝ ↦ x) measurable_id)
  have hsubset :
      {ω | blackTotalTime ω = redTotalTime ω} ⊆
        {ω | f ω = g ω} := by
    -- Proof comment: equality of the `ℝ≥0∞` total times forces equality after applying
    -- `ENNReal.toReal`.
    intro ω hω
    simpa [f, g] using congrArg ENNReal.toReal hω
  have hpreimage :
      {ω | f ω = g ω} =
        (fun ω : ClockTrajectory ↦ (f ω, g ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
    ext ω
    simp [f, g]
  -- Proof comment: the equal-total event embeds into the real diagonal event under the pair map,
  -- whose measure is already zero.
  refine measure_mono_null hsubset ?_
  rw [hpreimage, ← Measure.map_apply
    (show Measurable (fun ω : ClockTrajectory ↦ (f ω, g ω)) by
      have hblack : Measurable f := by
        simpa [f] using measurable_colorTotalTime_toReal true
      have hred : Measurable g := by
        simpa [g] using measurable_colorTotalTime_toReal false
      exact hblack.prodMk hred)
    (by
      exact measurableSet_eq_fun measurable_fst measurable_snd)]
  exact hdiagReal

/-- For positive rates `w n` with summable reciprocals, the exponential clock process almost surely
draws only one color from some draw index onward. -/
theorem clockLaw_ae_eventually_single_color
    (w : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n) (hsummable : Summable fun n : ℕ ↦ 1 / w n) :
    ∀ᵐ ω ∂ clockLaw w, ω ∈ eventuallySingleColorEvent :=
  by
    have hpos :
        ∀ᵐ ω ∂ clockLaw w, ∀ i : Bool × ℕ, 0 < ω i := by
      -- Proof comment: every fixed clock coordinate is almost surely positive, and the index set
      -- `Bool × ℕ` is countable, so the intersection of those full-measure events is still
      -- full-measure.
      rw [ae_all_iff]
      intro i
      simpa using clockCoordinate_ae_pos w hw i.1 i.2
    have hneq :
        ∀ᵐ ω ∂ clockLaw w, blackTotalTime ω ≠ redTotalTime ω := by
      -- Proof comment: the equal-total event has measure zero by the previous diagonal lemma, so
      -- almost surely the two total times are distinct.
      refine compl_mem_ae_iff.2 ?_
      exact totalTimes_equal_zero_measure w hw hsummable
    -- Proof comment: on the event of positive coordinates and unequal total times, one color
    -- finishes strictly first, and the deterministic characterization turns this into eventual
    -- monochromaticity.
    filter_upwards [hpos, hneq] with ω hωpos hωneq
    have hfinish : ω ∈ oneColorFinishesFirstEvent := by
      rcases lt_or_gt_of_ne hωneq with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr hgt
    exact
      (mem_eventuallySingleColorEvent_iff ω
        (fun color n ↦ hωpos (color, n))).2 hfinish

end ProbabilityTheory.WeightedPolyaUrn
