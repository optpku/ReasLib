/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Independence.FiniteHistory
public import ReasLib.Probability.Kernel.Translation
public import ReasLib.Probability.Process.Markov.OneStep
public import ReasLib.Probability.Process.Markov.TransitionLaw
public import ReasLib.Probability.RandomWalk.Path
public import Mathlib.MeasureTheory.MeasurableSpace.PreorderRestrict
public import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Path-space laws of additive random walks

The law of the walk started at `x` is the pushforward of the underlying
probability measure by the entire path of partial sums shifted by `x`.
Restricting or evaluating this law gives the corresponding finite-history or
single-time distribution.

For independent and identically distributed increments, the transition
kernel translates the common increment law by the current position.
The coordinate process under the path law realizes the powers of this kernel.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory
open scoped BigOperators MeasureTheory ProbabilityTheory

noncomputable section

namespace ProbabilityTheory.RandomWalk

universe u

variable {Ω : Type u} {d : ℕ}

/-- The path of the increment sequence `Y` started at `x`. At time `n`, its value is
`x` plus the sum of the increments with indices less than `n`. -/
@[expose] def pathFrom {E : Type*} [AddCommMonoid E]
    (x : E) (Y : ℕ → Ω → E) : Ω → ℕ → E :=
  fun ω n ↦ x + pathPartialSum (fun i ↦ Y i ω) n

/-- The random-walk path at time `n + 1` is its value at time `n` plus increment `Y n ω`. -/
theorem pathFrom_succ_apply {E : Type*} [AddCommMonoid E]
    (x : E) (Y : ℕ → Ω → E) (ω : Ω) (n : ℕ) :
    pathFrom x Y ω (n + 1) = pathFrom x Y ω n + Y n ω := by
  simp [pathFrom, pathPartialSum, Finset.sum_range_succ, add_assoc]

variable [MeasurableSpace Ω]

/-- Every fixed time coordinate of the random-walk path is strongly
measurable when the increments are. -/
theorem stronglyMeasurable_pathFrom_apply
    (x : Fin d → ℝ) (Y : ℕ → Ω → Fin d → ℝ)
    (hY_meas : ∀ n, StronglyMeasurable (Y n)) (n : ℕ) :
    StronglyMeasurable (fun ω ↦ pathFrom x Y ω n) := by
  -- The finite partial sum is strongly measurable coordinatewise, and adding the constant
  -- starting point preserves strong measurability.
  exact stronglyMeasurable_const.add
    (Finset.stronglyMeasurable_fun_sum (Finset.range n) fun i _ ↦ hY_meas i)

-- Proof sketch: use measurability of each increment coordinate `Y n`, then assemble the finite
-- partial sums coordinatewise and finally apply measurability into the product space on
-- `(ℕ → Fin d → ℝ)`.
/-- The partial-sum path map associated with strongly measurable increments is almost everywhere
measurable as a random element of path space. -/
theorem aemeasurable_pathFrom (P : ProbabilityMeasure Ω)
    (x : Fin d → ℝ) (Y : ℕ → Ω → Fin d → ℝ)
    (hY_meas : ∀ n, StronglyMeasurable (Y n)) :
    AEMeasurable (pathFrom x Y) P := by
  -- Check the path map coordinatewise and reassemble it in the product measurable space.
  refine AEMeasurable.of_eval fun n ↦ ?_
  exact (stronglyMeasurable_pathFrom_apply x Y hY_meas n).aemeasurable

/-- The path-space law of the random walk with starting point `x`, obtained by pushing the
underlying probability measure forward along the partial-sum path map. -/
@[expose] def pathLaw (P : ProbabilityMeasure Ω)
    (x : Fin d → ℝ) (Y : ℕ → Ω → Fin d → ℝ)
    (hY_meas : ∀ n, StronglyMeasurable (Y n)) : ProbabilityMeasure (ℕ → Fin d → ℝ) :=
  P.map (pathFrom x Y)

/-- Restricting the random-walk law to the first `n + 1` coordinates is
the same as pushing `P` forward by the corresponding random-walk prefix map. -/
theorem pathLaw_map_frestrictLe
    (P : ProbabilityMeasure Ω) (x : Fin d → ℝ) (Y : ℕ → Ω → Fin d → ℝ)
    (hY_meas : ∀ n, StronglyMeasurable (Y n)) (n : ℕ) :
    ((pathLaw P x Y hY_meas : Measure (ℕ → Fin d → ℝ)).map (Preorder.frestrictLe n)) =
      (P : Measure Ω).map (fun ω ↦ Preorder.frestrictLe n (pathFrom x Y ω)) := by
  -- Collapse the two successive pushforwards defining the prefix law into a single map from `Ω`.
  rw [pathLaw, ProbabilityMeasure.toMeasure_map]
  exact AEMeasurable.map_map_of_aemeasurable (Preorder.measurable_frestrictLe n).aemeasurable
    (aemeasurable_pathFrom P x Y hY_meas)

/-- The time-`n` marginal of the path-space law is the law of the
time-`n` partial sum under the original probability space. -/
theorem pathLaw_map_eval
    (P : ProbabilityMeasure Ω) (x : Fin d → ℝ) (Y : ℕ → Ω → Fin d → ℝ)
    (hY_meas : ∀ n, StronglyMeasurable (Y n)) (n : ℕ) :
    ((pathLaw P x Y hY_meas : Measure (ℕ → Fin d → ℝ)).map (Function.eval n)) =
      (P : Measure Ω).map (fun ω ↦ pathFrom x Y ω n) := by
  -- Compose the path pushforward with evaluation at time `n`.
  rw [pathLaw, ProbabilityMeasure.toMeasure_map]
  exact AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply n).aemeasurable
    (aemeasurable_pathFrom P x Y hY_meas)

/-- The pushforward of `P` by increment `Y 0`. -/
@[expose] def stepLaw (P : ProbabilityMeasure Ω)
    (Y : ℕ → Ω → Fin d → ℝ) (hY_meas : ∀ n, StronglyMeasurable (Y n)) :
    ProbabilityMeasure (Fin d → ℝ) :=
  P.map (Y 0)

/-- If every increment has the same distribution as `Y 0` under `P`, then each
increment pushforward is the step law. -/
theorem map_increment_eq_stepLaw
    (P : ProbabilityMeasure Ω) (Y : ℕ → Ω → Fin d → ℝ)
    (hY_meas : ∀ n, StronglyMeasurable (Y n))
    (hY_ident : ∀ n : ℕ, IdentDistrib (Y n) (Y 0) (P : Measure Ω) (P : Measure Ω))
    (n : ℕ) :
    (P : Measure Ω).map (Y n) = (stepLaw P Y hY_meas : Measure (Fin d → ℝ)) := by
  -- Transport the `n`th increment law to the common step law recorded at time `0`.
  simpa only [stepLaw, ProbabilityMeasure.toMeasure_map] using (hY_ident n).map_eq

/-- The transition kernel translates the law of increment `Y 0` by the current position. -/
abbrev stepKernel (P : ProbabilityMeasure Ω)
    (Y : ℕ → Ω → Fin d → ℝ) (hY_meas : ∀ n, StronglyMeasurable (Y n)) :
    Kernel (Fin d → ℝ) (Fin d → ℝ) :=
  Kernel.translate (stepLaw P Y hY_meas : Measure (Fin d → ℝ))

/-- The transition kernel at `z` is the translated step law
`δ_z ∗ ν`. -/
theorem stepKernel_apply
    (P : ProbabilityMeasure Ω) (Y : ℕ → Ω → Fin d → ℝ)
    (hY_meas : ∀ n, StronglyMeasurable (Y n)) (z : Fin d → ℝ) :
    stepKernel P Y hY_meas z =
      Measure.dirac z ∗ (stepLaw P Y hY_meas : Measure (Fin d → ℝ)) := by
  -- Unfold the translated kernel and apply the convolution-kernel row formula.
  simpa [stepKernel] using
    Kernel.translate_apply (stepLaw P Y hY_meas : Measure (Fin d → ℝ)) z

/-- Reconstruct the walk prefix up to time `s` from the first `s`
increments. -/
private def prefixFromIncrements (x : Fin d → ℝ) (s : ℕ) :
    (Fin s → Fin d → ℝ) → Finset.Iic s → Fin d → ℝ :=
  fun u i ↦ x + ∑ j : Fin i.1, u ⟨(j : ℕ), lt_of_lt_of_le j.2 (Finset.mem_Iic.1 i.2)⟩

/-- The prefix reconstruction map is measurable. -/
private theorem measurable_prefixFromIncrements (x : Fin d → ℝ) (s : ℕ) :
    Measurable (prefixFromIncrements x s) := by
  refine Measurable.of_eval fun i ↦ ?_
  have hsum :
      Measurable
        (fun u : Fin s → Fin d → ℝ ↦
          ∑ j : Fin i.1, u ⟨(j : ℕ), lt_of_lt_of_le j.2 (Finset.mem_Iic.1 i.2)⟩) := by
    -- Each summand is a measurable projection from the prefix increment tuple.
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    let idx : Fin s := ⟨(j : ℕ), lt_of_lt_of_le j.2 (Finset.mem_Iic.1 i.2)⟩
    exact measurable_pi_apply idx
  exact measurable_const.add hsum

omit [MeasurableSpace Ω] in
/-- The random-walk prefix is obtained by applying the reconstruction map
to the prefix increment tuple. -/
private theorem prefix_pathFrom_eq_comp
    (x : Fin d → ℝ) (Y : ℕ → Ω → Fin d → ℝ) (s : ℕ) :
    (fun ω ↦ Preorder.frestrictLe s (pathFrom x Y ω)) =
      prefixFromIncrements x s ∘ (fun ω ↦ fun i : Fin s ↦ Y i ω) := by
  funext ω
  funext i
  -- Proof comment: each prefix coordinate is the start point plus the sum of the preceding
  -- increments, rewritten from `Finset.range i` to `Fin i`.
  rw [Function.comp_apply, Preorder.frestrictLe_apply, pathFrom,
    pathPartialSum, ← Fin.sum_univ_eq_sum_range]
  simp [prefixFromIncrements]

/-- The random-walk history up to time `s` depends only on the prefix
increments and is independent of the fresh increment `Y s`. -/
private theorem prefix_pathFrom_indep_increment
    (P : ProbabilityMeasure Ω) (Y : ℕ → Ω → Fin d → ℝ)
    (hY_meas : ∀ n, Measurable (Y n))
    (hY_indep : iIndepFun Y (P : Measure Ω))
    (x : Fin d → ℝ) (s : ℕ) :
    IndepFun (fun ω ↦ Preorder.frestrictLe s (pathFrom x Y ω)) (Y s) (P : Measure Ω) := by
  have hPrefix :
      IndepFun (fun ω ↦ fun i : Fin s ↦ Y i ω) (Y s) (P : Measure Ω) :=
    show IndepFun (fun ω ↦ randomized_block_history (fun m ↦ Y m ω) s) (Y s) (P : Measure Ω) from
      randomizedBlockHistoryIndepCurrent s hY_meas hY_indep
  rw [prefix_pathFrom_eq_comp (x := x) (Y := Y) (s := s)]
  simpa [Function.comp] using
    hPrefix.comp (measurable_prefixFromIncrements x s) measurable_id

/-- Under the path law `pathLaw P z Y hY_meas`, conditioning the
next coordinate on the history up to time `s` yields the translated step law at the present
state. -/
private theorem pathLaw_oneStepConditionalProb
    (P : ProbabilityMeasure Ω) (Y : ℕ → Ω → Fin d → ℝ)
    (hY_meas : ∀ n, StronglyMeasurable (Y n))
    (hY_indep : iIndepFun Y (P : Measure Ω))
    (hY_ident : ∀ n : ℕ, IdentDistrib (Y n) (Y 0) (P : Measure Ω) (P : Measure Ω))
    (z : Fin d → ℝ) ⦃A : Set (Fin d → ℝ)⦄ (hA : MeasurableSet A) (s : ℕ) :
    (pathLaw P z Y hY_meas : Measure (ℕ → Fin d → ℝ))⟦Function.eval (s + 1) ⁻¹' A |
        generatedFiltrationSpace Function.eval s⟧
      =ᵐ[(pathLaw P z Y hY_meas : Measure (ℕ → Fin d → ℝ))]
        fun ξ ↦ ((stepKernel P Y hY_meas) (ξ s)).real A := by
  let μ : Measure (ℕ → Fin d → ℝ) := (pathLaw P z Y hY_meas : Measure (ℕ → Fin d → ℝ))
  let last : Finset.Iic s := ⟨s, Finset.mem_Iic.2 le_rfl⟩
  let H : (ℕ → Fin d → ℝ) → Finset.Iic s → Fin d → ℝ := Preorder.frestrictLe s
  let Hx : Ω → Finset.Iic s → Fin d → ℝ := fun ω ↦ Preorder.frestrictLe s (pathFrom z Y ω)
  let ν : Measure (Fin d → ℝ) := (stepLaw P Y hY_meas : Measure (Fin d → ℝ))
  let κ : Kernel (Finset.Iic s → Fin d → ℝ) (Fin d → ℝ) :=
    (stepKernel P Y hY_meas).comap (fun h ↦ h last) (measurable_pi_apply last)
  have hY_measurable : ∀ n, Measurable (Y n) := fun n ↦ (hY_meas n).measurable
  have hH_meas : Measurable H := Preorder.measurable_frestrictLe s
  have hnext_meas :
      Measurable (Function.eval (s + 1) : (ℕ → Fin d → ℝ) → Fin d → ℝ) :=
    measurable_pi_apply (s + 1)
  have hHx_meas : Measurable Hx := by
    change Measurable (fun ω ↦ Preorder.frestrictLe s (pathFrom z Y ω))
    rw [prefix_pathFrom_eq_comp (x := z) (Y := Y) (s := s)]
    refine (measurable_prefixFromIncrements z s).comp ?_
    refine Measurable.of_eval fun i ↦ ?_
    exact hY_measurable i
  have hH_map : μ.map H = (P : Measure Ω).map Hx := by
    -- Proof comment: restricting the path law to the first `s + 1` coordinates is the same as
    -- restricting the underlying random-walk path map before pushing forward.
    simpa [μ, H, Hx] using pathLaw_map_frestrictLe P z Y hY_meas s
  have hstep_map : (P : Measure Ω).map (Y s) = ν :=
    map_increment_eq_stepLaw P Y hY_meas hY_ident s
  have hκ_apply :
      ∀ h : Finset.Iic s → Fin d → ℝ,
        κ h = Measure.map (fun u : Fin d → ℝ ↦ h last + u) ν := by
    intro h
    dsimp only [κ]
    rw [Kernel.comap_apply, stepKernel_apply, Measure.dirac_conv]
  have hHU_map_Ω :
      (P : Measure Ω).map (fun ω ↦ (Hx ω, Y s ω)) = ((P : Measure Ω).map Hx).prod ν := by
    have h_indep :
        IndepFun Hx (Y s) (P : Measure Ω) :=
      prefix_pathFrom_indep_increment P Y hY_measurable hY_indep z s
    have hpair :=
      (indepFun_iff_map_prod_eq_prod_map_map
        (μ := (P : Measure Ω)) (f := Hx) (g := Y s)
        hHx_meas.aemeasurable (hY_measurable s).aemeasurable).mp h_indep
    -- Proof comment: independence of the walk history and the fresh increment factors their
    -- joint law into the product of the prefix law and the common step law.
    simpa [hstep_map] using hpair
  have hpair :
      μ.map (fun ξ ↦ (H ξ, Function.eval (s + 1) ξ)) = μ.map H ⊗ₘ κ := by
    let shiftPair :
        (Finset.Iic s → Fin d → ℝ) × (Fin d → ℝ) →
          (Finset.Iic s → Fin d → ℝ) × (Fin d → ℝ) := fun v ↦
      (v.1, v.1 last + v.2)
    have hshiftPairMeas : Measurable shiftPair := by
      fun_prop
    have hcomp :
        ((μ.map H).prod ν).map shiftPair = μ.map H ⊗ₘ κ := by
      refine Measure.ext_prod ?_
      intro hs t ht_hs ht_t
      have hshiftPairPre : MeasurableSet (shiftPair ⁻¹' (hs ×ˢ t)) := by
        exact hshiftPairMeas (ht_hs.prod ht_t)
      have hslice :
          (fun h : Finset.Iic s → Fin d → ℝ ↦
            ν (Prod.mk h ⁻¹' (shiftPair ⁻¹' (hs ×ˢ t)))) =
              hs.indicator (fun h ↦ κ h t) := by
        funext h
        by_cases hh : h ∈ hs
        · have hpre :
            Prod.mk h ⁻¹' (shiftPair ⁻¹' (hs ×ˢ t)) =
              (fun u : Fin d → ℝ ↦ h last + u) ⁻¹' t := by
            ext u
            simp [shiftPair, hh]
          rw [hpre, Set.indicator_of_mem hh, hκ_apply h, Measure.map_apply (by fun_prop) ht_t]
        · have hpre :
            Prod.mk h ⁻¹' (shiftPair ⁻¹' (hs ×ˢ t)) = ∅ := by
            ext u
            simp [shiftPair, hh]
          simp [hpre, Set.indicator, hh]
      rw [Measure.map_apply hshiftPairMeas (ht_hs.prod ht_t)]
      rw [Measure.compProd_apply_prod ht_hs ht_t]
      rw [Measure.prod_apply hshiftPairPre]
      rw [hslice, lintegral_indicator ht_hs]
    -- Proof comment: rewrite the next position as the last history coordinate plus the fresh
    -- increment, then transport the factored joint law from the increment space.
    calc
      μ.map (fun ξ ↦ (H ξ, Function.eval (s + 1) ξ))
          = (P : Measure Ω).map (fun ω ↦ (Hx ω, pathFrom z Y ω (s + 1))) := by
              simp only [μ, pathLaw, ProbabilityMeasure.toMeasure_map]
              exact AEMeasurable.map_map_of_aemeasurable
                (hH_meas.prodMk hnext_meas).aemeasurable
                (aemeasurable_pathFrom P z Y hY_meas)
      _ = ((P : Measure Ω).map (fun ω ↦ (Hx ω, Y s ω))).map shiftPair := by
            rw [Measure.map_map hshiftPairMeas (hHx_meas.prodMk (hY_measurable s))]
            refine Measure.map_congr <| Filter.Eventually.of_forall fun ω ↦ ?_
            simp [shiftPair, Hx, last, pathFrom_succ_apply]
      _ = (((P : Measure Ω).map Hx).prod ν).map shiftPair := by
            rw [hHU_map_Ω]
      _ = μ.map H ⊗ₘ κ := by
            simpa [hH_map] using hcomp
  have hcond :
      condDistrib (Function.eval (s + 1)) H μ =ᵐ[μ.map H] κ :=
    condDistrib_ae_eq_of_measure_eq_compProd hH_meas.aemeasurable hnext_meas.aemeasurable hpair
  have hcondexp :
      μ⟦(Function.eval (s + 1)) ⁻¹' A | MeasurableSpace.comap H inferInstance⟧ =ᵐ[μ]
        fun ξ ↦ (condDistrib (Function.eval (s + 1)) H μ (H ξ)).real A := by
    -- Proof comment: identify the conditional probability with the conditional-distribution
    -- kernel evaluated at the observed prefix.
    simpa using
      (condDistrib_ae_eq_condExp (μ := μ) (X := H) (Y := Function.eval (s + 1))
        hH_meas hnext_meas hA).symm
  have hcond_comp :
      (fun ξ ↦ (condDistrib (Function.eval (s + 1)) H μ (H ξ)).real A) =ᵐ[μ]
        fun ξ ↦ (κ (H ξ)).real A := by
    filter_upwards [ae_eq_comp hH_meas.aemeasurable hcond] with ξ hξ
    simpa [Function.comp] using congrArg (fun ν' : Measure (Fin d → ℝ) ↦ ν'.real A) hξ
  rw [generatedFiltrationSpace_eq_prefixComap Function.eval s]
  exact hcondexp.trans <|
    hcond_comp.trans <|
      Filter.Eventually.of_forall fun ξ ↦ by
        dsimp only [κ]
        simp only [Kernel.comap_apply, H, Preorder.frestrictLe_apply, last]

/-- For strongly measurable i.i.d. increments `Y` under `P`, the coordinate process under
the starting laws `z ↦ pathLaw P z Y hY_meas` realizes the powers of the step kernel. -/
theorem isMarkovProcessRealization_pathLaw
    (P : ProbabilityMeasure Ω) (Y : ℕ → Ω → Fin d → ℝ)
    (hY_meas : ∀ n, StronglyMeasurable (Y n))
    (hY_indep : iIndepFun Y (P : Measure Ω))
    (hY_ident : ∀ n : ℕ, IdentDistrib (Y n) (Y 0) (P : Measure Ω) (P : Measure Ω)) :
    IsMarkovProcessRealization
      (fun n : ℕ ↦ stepKernel P Y hY_meas ^ n)
      (fun z ↦ pathLaw P z Y hY_meas)
      (Function.eval : ℕ → (ℕ → Fin d → ℝ) → Fin d → ℝ) := by
  refine ProbabilityTheory.isMarkovProcessRealization_of_oneStepKernel
    (κ₁ := stepKernel P Y hY_meas)
    (P := fun z ↦ pathLaw P z Y hY_meas)
    (X := Function.eval)
    (hmeas := measurable_pi_apply)
    (hstart := ?_)
    (hstep := ?_)
  · intro z
    calc
      ((pathLaw P z Y hY_meas : Measure (ℕ → Fin d → ℝ)).map (Function.eval 0))
          = (P : Measure Ω).map (fun ω ↦ pathFrom z Y ω 0) := by
              exact pathLaw_map_eval P z Y hY_meas 0
      _ = (P : Measure Ω).map (fun _ : Ω ↦ z) := by
            refine Measure.map_congr <| Filter.Eventually.of_forall fun ω ↦ ?_
            simp [pathFrom, pathPartialSum_zero]
      _ = Measure.dirac z := by
            simp [Measure.map_const]
  · intro z A hA s
    exact pathLaw_oneStepConditionalProb
      P Y hY_meas hY_indep hY_ident z hA s

/-- For strongly measurable i.i.d. increments `Y` in `ℝ^d` under `P` and any start `x`,
the coordinate process under the partial-sum path law has the Markov property with
respect to its natural filtration. -/
theorem hasNaturalMarkovProperty_pathLaw
    (P : ProbabilityMeasure Ω) (Y : ℕ → Ω → Fin d → ℝ)
    (hY_meas : ∀ n, StronglyMeasurable (Y n))
    (hY_indep : iIndepFun Y (P : Measure Ω))
    (hY_ident : ∀ n : ℕ, IdentDistrib (Y n) (Y 0) (P : Measure Ω) (P : Measure Ω))
    (x : Fin d → ℝ) :
    HasNaturalMarkovProperty
      (pathLaw P x Y hY_meas : Measure (ℕ → Fin d → ℝ))
      (Function.eval : ℕ → (ℕ → Fin d → ℝ) → Fin d → ℝ) := by
  exact
    (isMarkovProcessRealization_pathLaw
      P Y hY_meas hY_indep hY_ident).hasNaturalMarkovProperty x

end ProbabilityTheory.RandomWalk
