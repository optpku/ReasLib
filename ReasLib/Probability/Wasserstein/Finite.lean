/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.Wasserstein.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Wasserstein duality on finite metric subsets

For probability laws on a finite metric subset, the transport cost given by
distance attains its minimum over couplings. The module bounds the minimum
by the dual supremum of differences of integrals against 1-Lipschitz functions
that vanish at a fixed anchor. It constructs such a function attaining the
Wasserstein distance, using the relation between feasible transport potentials
and the support of an optimal coupling.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

open MeasureTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

universe u

namespace ProbabilityTheory

variable {E : Type u} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
variable [CompleteSpace E] [SecondCountableTopology E]

/-- For fixed finite marginals, the finite-coupling constraint set is
closed in the weak topology on probability measures. -/
private theorem isClosed_setOf_isCoupling
    {t : Set E} (P Q : ProbabilityMeasure t) :
    IsClosed {π : ProbabilityMeasure (t × t) | IsCoupling π P Q} := by
  let fstPush : ProbabilityMeasure (t × t) → ProbabilityMeasure t :=
    fun π ↦ π.map continuous_fst.measurable.aemeasurable
  let sndPush : ProbabilityMeasure (t × t) → ProbabilityMeasure t :=
    fun π ↦ π.map continuous_snd.measurable.aemeasurable
  have hfstCont : Continuous fstPush := ProbabilityMeasure.continuous_map continuous_fst
  have hsndCont : Continuous sndPush := ProbabilityMeasure.continuous_map continuous_snd
  have hdescr :
      {π : ProbabilityMeasure (t × t) | IsCoupling π P Q} =
        fstPush ⁻¹' {P} ∩ sndPush ⁻¹' {Q} := by
    -- Proof comment: a coupling is exactly a probability measure whose two coordinate
    -- pushforwards equal the prescribed marginals.
    ext π
    simp [fstPush, sndPush, isCoupling_iff]
  -- Proof comment: the marginal constraints are inverse images of singleton sets under
  -- continuous pushforward maps, hence closed.
  rw [hdescr]
  exact (isClosed_singleton.preimage hfstCont).inter
    (isClosed_singleton.preimage hsndCont)

/-- On a finite subtype, the real-valued transport cost depends
continuously on the coupling. -/
private theorem continuous_couplingCost
    {t : Set E} (htfin : t.Finite) :
    Continuous fun π : ProbabilityMeasure (t × t) ↦
      ∫ z : t × t, dist z.1 z.2 ∂(π : Measure (t × t)) := by
  classical
  -- Local instance justification (proof-local temporary data): compactness of the finite metric subtype uses the Finite instance from htfin.
  letI : Finite t := htfin.to_subtype
  let costMap : C(t × t, ℝ) := ⟨fun z ↦ dist z.1 z.2, continuous_fst.dist continuous_snd⟩
  -- Proof comment: finite subtypes are compact, so integrating a continuous cost function against
  -- a probability measure varies continuously with the measure.
  simpa [costMap] using
    (ProbabilityMeasure.continuous_integral_continuousMap (f := costMap))

/-- On a finite subtype, the transport cost attains its minimum over
all couplings of the prescribed marginals. -/
public theorem existsOptimalFiniteCoupling
    {t : Set E} (htfin : t.Finite) (P Q : ProbabilityMeasure t) :
    ∃ πopt : Coupling P Q,
      ∀ π : Coupling P Q,
        ∫ z : t × t, dist z.1 z.2 ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) ≤
          ∫ z : t × t, dist z.1 z.2 ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
  classical
  -- Local instance justification (proof-local temporary data): compactness of the finite metric subtype uses the Finite instance from htfin.
  letI : Finite t := htfin.to_subtype
  let S : Set (ProbabilityMeasure (t × t)) := {π | IsCoupling π P Q}
  have hScompact : IsCompact S := by
    exact (isClosed_setOf_isCoupling (P := P) (Q := Q)).isCompact
  have hSnonempty : S.Nonempty := by
    exact ⟨P.prod Q, isCoupling_prod P Q⟩
  let cost : ProbabilityMeasure (t × t) → ℝ :=
    fun π ↦ ∫ z : t × t, dist z.1 z.2 ∂(π : Measure (t × t))
  obtain ⟨πopt, hπoptS, hminEq, hminLe⟩ :=
    hScompact.exists_sInf_image_eq_and_le hSnonempty
      (continuous_couplingCost (htfin := htfin)).continuousOn
  refine ⟨⟨πopt, hπoptS⟩, ?_⟩
  intro π
  exact hminLe π.1 π.2

/-- A feasible finite pair of transport potentials collapses to one
Lipschitz potential that dominates the first potential and negates the second. -/
private theorem existsLipschitzPotential_of_transportInequalities
    {t : Set E} (htfin : t.Finite) {α : ℝ} (hα : 0 ≤ α)
    {u v : t → ℝ}
    (hfeas : ∀ x y, u x + v y ≤ α * dist x y) :
    ∃ g : t → ℝ, LipschitzWith (Real.toNNReal α) g ∧
      (∀ x, u x ≤ g x) ∧
      (∀ y, v y ≤ -g y) := by
  classical
  by_cases hne : Nonempty t
  · let g : t → ℝ := fun x ↦ iInf fun y : t ↦ α * dist x y - v y
    have hB : ∀ x : t, BddBelow (Set.range fun y : t ↦ α * dist x y - v y) := by
      intro x
      rcases hne with ⟨z⟩
      refine ⟨u z - α * dist z x, ?_⟩
      rintro w ⟨y, rfl⟩
      -- Proof comment: one feasible row of the transport inequalities gives a uniform lower bound
      -- for the inf-envelope defining `g x`.
      have htri : dist z y ≤ dist z x + dist x y := dist_triangle _ _ _
      have hmul : α * dist z y ≤ α * (dist z x + dist x y) :=
        mul_le_mul_of_nonneg_left htri hα
      linarith [hfeas z y, hmul]
    have hu_le : ∀ x : t, u x ≤ g x := by
      intro x
      -- Proof comment: the feasibility inequalities place `u x` below every candidate in the
      -- defining infimum, hence below `g x` itself.
      refine le_ciInf fun y ↦ ?_
      linarith [hfeas x y]
    have hv_le : ∀ y : t, v y ≤ -g y := by
      intro y
      -- Proof comment: evaluating the inf-envelope at the diagonal point `y` forces `g y` below
      -- `-v y`, since the transport cost of the diagonal is zero.
      have hdiag : g y ≤ α * dist y y - v y := ciInf_le (hB y) y
      have hdiag' : g y ≤ -v y := by simpa using hdiag
      linarith
    have hgLip : LipschitzWith (Real.toNNReal α) g := by
      -- Proof comment: the inf-envelope is `α`-Lipschitz because every defining term changes by
      -- at most `α * dist x y` when the base point moves from `y` to `x`.
      refine LipschitzWith.of_le_add_mul' α ?_
      intro x y
      rw [← sub_le_iff_le_add]
      refine le_ciInf fun z ↦ ?_
      rw [sub_le_iff_le_add]
      have htri : dist x z ≤ dist x y + dist y z := dist_triangle _ _ _
      have hmul : α * dist x z ≤ α * (dist x y + dist y z) :=
        mul_le_mul_of_nonneg_left htri hα
      have hxz : g x ≤ α * dist x z - v z := ciInf_le (hB x) z
      linarith
    exact ⟨g, hgLip, hu_le, hv_le⟩
  · have hempty : IsEmpty t := ⟨fun x ↦ hne ⟨x⟩⟩
    -- Proof comment: the empty subtype has a unique witness function, and all side conditions are
    -- vacuous.
    refine ⟨fun _ ↦ 0, LipschitzWith.const' (K := Real.toNNReal α) 0, ?_, ?_⟩
    · intro x
      exact False.elim (hempty.false x)
    · intro y
      exact False.elim (hempty.false y)

/-- Subtracting the anchor value from a finite Lipschitz witness keeps
the witness `1`-Lipschitz and leaves its integral difference unchanged. -/
private theorem anchorShift_integralDifference_eq
    {t : Set E} (htfin : t.Finite) (a₀ : t) (P Q : ProbabilityMeasure t) {g : t → ℝ}
    (hgLip : LipschitzWith 1 g) :
    ∃ g₀ : t → ℝ, g₀ a₀ = 0 ∧
      LipschitzWith 1 g₀ ∧
      (∫ x, g₀ x ∂(P : Measure t) - ∫ x, g₀ x ∂(Q : Measure t) =
        ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t)) := by
  classical
  -- Local instance justification (proof-local temporary data): finite-type integrability uses the Finite instance from htfin.
  letI : Finite t := htfin.to_subtype
  let g₀ : t → ℝ := fun x ↦ g x - g a₀
  have hg₀_zero : g₀ a₀ = 0 := by
    simp [g₀]
  have hg₀Lip : LipschitzWith 1 g₀ := by
    -- Proof comment: subtracting a constant preserves the `1`-Lipschitz bound.
    simpa [g₀, sub_eq_add_neg] using hgLip.sub (LipschitzWith.const (g a₀))
  have hPg : Integrable g (P : Measure t) := MeasureTheory.Integrable.of_finite
  have hQg : Integrable g (Q : Measure t) := MeasureTheory.Integrable.of_finite
  have hPg₀ :
      ∫ x, g₀ x ∂(P : Measure t) = ∫ x, g x ∂(P : Measure t) - g a₀ := by
    -- Proof comment: anchor-shifting subtracts the same constant from the `P`-expectation.
    calc
      ∫ x, g₀ x ∂(P : Measure t) = ∫ x, (g x + (-g a₀)) ∂(P : Measure t) := by
        simp [g₀, sub_eq_add_neg]
      _ = ∫ x, g x ∂(P : Measure t) + ∫ x, (-g a₀) ∂(P : Measure t) := by
        rw [MeasureTheory.integral_add hPg (integrable_const (-g a₀))]
      _ = ∫ x, g x ∂(P : Measure t) - g a₀ := by
        rw [MeasureTheory.integral_const]
        simp [probReal_univ, sub_eq_add_neg]
  have hQg₀ :
      ∫ x, g₀ x ∂(Q : Measure t) = ∫ x, g x ∂(Q : Measure t) - g a₀ := by
    -- Proof comment: the same constant-cancellation identity holds for the `Q`-expectation.
    calc
      ∫ x, g₀ x ∂(Q : Measure t) = ∫ x, (g x + (-g a₀)) ∂(Q : Measure t) := by
        simp [g₀, sub_eq_add_neg]
      _ = ∫ x, g x ∂(Q : Measure t) + ∫ x, (-g a₀) ∂(Q : Measure t) := by
        rw [MeasureTheory.integral_add hQg (integrable_const (-g a₀))]
      _ = ∫ x, g x ∂(Q : Measure t) - g a₀ := by
        rw [MeasureTheory.integral_const]
        simp [probReal_univ, sub_eq_add_neg]
  refine ⟨g₀, hg₀_zero, hg₀Lip, ?_⟩
  linarith [hPg₀, hQg₀]

/-- On a finite subtype, the Wasserstein distance is finite because the
product coupling has finite transport cost. -/
private theorem finiteSubtype_wassersteinDistance_lt_top
    {t : Set E} (htfin : t.Finite) (P Q : ProbabilityMeasure t) :
    wassersteinDistance P Q < ∞ := by
  classical
  -- Local instance justification (proof-local temporary data): the finite enumeration of this subtype requires a Fintype built from htfin.
  letI : Fintype t := htfin.fintype
  let C : ℝ := ∑ z : t × t, dist z.1 z.2
  have hC_nonneg : 0 ≤ C := by
    -- Proof comment: the finite transport-cost bound is a sum of nonnegative distances.
    exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  have hbound :
      ∀ z : t × t, ENNReal.ofReal (dist z.1 z.2) ≤ ENNReal.ofReal C := by
    intro z
    refine ENNReal.ofReal_le_ofReal ?_
    exact le_trans
      (Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (Finset.mem_univ z))
      le_rfl
  have hprodCost_lt :
      ∫⁻ z : t × t, ENNReal.ofReal (dist z.1 z.2)
          ∂((P.prod Q : ProbabilityMeasure (t × t)) : Measure (t × t)) < ∞ := by
    calc
      ∫⁻ z : t × t, ENNReal.ofReal (dist z.1 z.2)
          ∂((P.prod Q : ProbabilityMeasure (t × t)) : Measure (t × t)) ≤
          ∫⁻ _ : t × t, ENNReal.ofReal C
            ∂((P.prod Q : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
        exact lintegral_mono fun z ↦ hbound z
      _ = ENNReal.ofReal C *
            ((P.prod Q : ProbabilityMeasure (t × t)) : Measure (t × t)) Set.univ := by
        rw [lintegral_const]
      _ = ENNReal.ofReal C := by
        simp
      _ < ∞ := ENNReal.ofReal_lt_top
  -- Proof comment: the defining infimum is bounded above by the cost of the product coupling.
  refine lt_of_le_of_lt ?_ hprodCost_lt
  rw [wassersteinDistance]
  exact sInf_le ⟨⟨P.prod Q, isCoupling_prod P Q⟩, rfl⟩

/-- The anchored finite dual set always contains `0`, witnessed by the
zero function. -/
private theorem zeroAnchoredPotential_mem_finiteDualSet
    {t : Set E} (a₀ : t) (P Q : ProbabilityMeasure t) :
    0 ∈ {r : ℝ | ∃ g : t → ℝ,
      g a₀ = 0 ∧
        LipschitzWith 1 g ∧
        r = ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t)} := by
  -- Proof comment: the zero function is anchored, `1`-Lipschitz, and has zero signed integral.
  refine ⟨fun _ ↦ 0, by simp, LipschitzWith.const' (K := 1) 0, ?_⟩
  simp

/-- An exact anchored finite dual maximizer immediately yields every
strict lower witness below the Wasserstein value. -/
private theorem existsAnchoredPotential_gt_of_lt_of_exactWitness
    {t : Set E} (a₀ : t) (P Q : ProbabilityMeasure t)
    (hexact :
      ∃ g : t → ℝ,
        g a₀ = 0 ∧
          LipschitzWith 1 g ∧
          (wassersteinDistance P Q).toReal =
            ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t)) :
    ∀ r : ℝ, r < (wassersteinDistance P Q).toReal →
      ∃ g : t → ℝ,
        g a₀ = 0 ∧
          LipschitzWith 1 g ∧
          r < ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t) := by
  intro r hr
  rcases hexact with ⟨g, hg₀, hgLip, hgEq⟩
  refine ⟨g, hg₀, hgLip, ?_⟩
  -- Proof comment: the exact witness already realizes the Wasserstein value, so every strict
  -- lower real bound is automatically beaten by the same witness.
  rw [← hgEq]
  exact hr

/-- On a real-valued metric target, `1`-Lipschitz continuity is
equivalent to the pointwise bound `‖g x - g y‖ ≤ dist x y`. -/
private theorem lipschitzWith_one_iff_norm_sub_le_dist
    {t : Set E} {g : t → ℝ} :
    LipschitzWith 1 g ↔ ∀ x y, ‖g x - g y‖ ≤ dist x y := by
  constructor
  · intro hg x y
    -- Proof comment: specialize the Lipschitz estimate to the pair `(x, y)` and rewrite the real
    -- distance as a norm of the difference.
    simpa [Real.dist_eq] using hg.dist_le_mul x y
  · intro hg
    -- Proof comment: the pointwise norm bound is exactly the defining distance inequality for a
    -- `1`-Lipschitz map.
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa [Real.dist_eq] using hg x y

/-- The anchored finite dual feasible set is compact in the product
topology on `t → ℝ`. -/
private theorem anchoredFeasibleSet_isCompact
    {t : Set E} (a₀ : t) :
    IsCompact {g : t → ℝ | g a₀ = 0 ∧ LipschitzWith 1 g} := by
  let box : Set (t → ℝ) := Set.pi Set.univ fun x ↦ Set.Icc (-dist x a₀) (dist x a₀)
  have hbox : IsCompact box := by
    -- Proof comment: each coordinate interval is compact, so Tychonoff gives compactness of the
    -- full product box.
    exact isCompact_univ_pi fun x ↦ isCompact_Icc
  have hclosed :
      IsClosed {g : t → ℝ | g a₀ = 0 ∧ LipschitzWith 1 g} := by
    have hanchor : IsClosed {g : t → ℝ | g a₀ = 0} :=
      isClosed_eq (continuous_apply a₀) continuous_const
    have hlip :
        IsClosed {g : t → ℝ | LipschitzWith 1 g} := by
      have hlip_eq :
          {g : t → ℝ | LipschitzWith 1 g} =
            ⋂ x : t, ⋂ y : t, {g : t → ℝ | ‖g x - g y‖ ≤ dist x y} := by
        ext g
        simpa [lipschitzWith_one_iff_norm_sub_le_dist (g := g)]
      rw [hlip_eq]
      refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_
      -- Proof comment: each pairwise Lipschitz constraint is a closed inequality because the
      -- coordinate-difference map is continuous.
      exact isClosed_Iic.preimage (((continuous_apply x).sub (continuous_apply y)).norm)
    -- Proof comment: the anchored feasible set is the intersection of the closed anchor
    -- condition and the closed family of pairwise Lipschitz inequalities.
    simpa [Set.setOf_and] using hanchor.inter hlip
  have hsubset :
      {g : t → ℝ | g a₀ = 0 ∧ LipschitzWith 1 g} ⊆ box := by
    intro g hg
    rcases hg with ⟨hg₀, hgLip⟩
    -- Proof comment: anchoring and `1`-Lipschitz continuity force every coordinate into the
    -- distance box centered at `0`.
    simp [box]
    constructor
    · intro x
      exact (abs_le.mp <| by
        simpa [Real.dist_eq, hg₀, Real.norm_eq_abs] using hgLip.dist_le_mul x a₀).1
    · intro x
      exact (abs_le.mp <| by
        simpa [Real.dist_eq, hg₀, Real.norm_eq_abs] using hgLip.dist_le_mul x a₀).2
  -- Proof comment: a closed subset of the compact coordinate box is compact.
  exact hbox.of_isClosed_subset hclosed hsubset

/-- On a finite subtype, the anchored dual objective depends
continuously on the witness function. -/
private theorem continuous_anchoredDualObjective
    {t : Set E} (htfin : t.Finite) (P Q : ProbabilityMeasure t) :
    Continuous fun g : t → ℝ ↦
      ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t) := by
  classical
  -- Local instance justification (proof-local temporary data): the finite enumeration of this subtype requires a Fintype built from htfin.
  letI : Fintype t := htfin.fintype
  have hP :
      (fun g : t → ℝ ↦ ∫ x, g x ∂(P : Measure t)) =
        fun g : t → ℝ ↦ ∑ x, (P : Measure t).real {x} * g x := by
    funext g
    -- Proof comment: on the finite subtype, the `P`-integral is a finite weighted sum of the
    -- coordinate evaluations.
    simpa [smul_eq_mul] using
      (MeasureTheory.integral_fintype (μ := (P : Measure t)) (f := g)
        (MeasureTheory.Integrable.of_finite : Integrable g (P : Measure t)))
  have hQ :
      (fun g : t → ℝ ↦ ∫ x, g x ∂(Q : Measure t)) =
        fun g : t → ℝ ↦ ∑ x, (Q : Measure t).real {x} * g x := by
    funext g
    -- Proof comment: the same finite-sum formula holds for the `Q`-integral.
    simpa [smul_eq_mul] using
      (MeasureTheory.integral_fintype (μ := (Q : Measure t)) (f := g)
        (MeasureTheory.Integrable.of_finite : Integrable g (Q : Measure t)))
  have hcontP :
      Continuous fun g : t → ℝ ↦ ∑ x, (P : Measure t).real {x} * g x := by
    -- Proof comment: finite sums of coordinate evaluations are continuous in the product
    -- topology.
    fun_prop
  have hcontQ :
      Continuous fun g : t → ℝ ↦ ∑ x, (Q : Measure t).real {x} * g x := by
    -- Proof comment: the same continuity statement holds for the `Q`-integral rewrite.
    fun_prop
  have hcontP' : Continuous fun g : t → ℝ ↦ ∫ x, g x ∂(P : Measure t) := by
    simpa [hP] using hcontP
  have hcontQ' : Continuous fun g : t → ℝ ↦ ∫ x, g x ∂(Q : Measure t) := by
    simpa [hQ] using hcontQ
  -- Proof comment: subtract the two continuous finite-sum functionals.
  exact hcontP'.sub hcontQ'

/-- Compactness of the anchored feasible set yields a maximizing
anchored finite Kantorovich potential. -/
private theorem existsMaximizingAnchoredPotential
    {t : Set E} (htfin : t.Finite) (a₀ : t) (P Q : ProbabilityMeasure t) :
    ∃ g : t → ℝ,
      g a₀ = 0 ∧
        LipschitzWith 1 g ∧
        ∀ h : t → ℝ, h a₀ = 0 → LipschitzWith 1 h →
          ∫ x, h x ∂(P : Measure t) - ∫ x, h x ∂(Q : Measure t) ≤
            ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t) := by
  let feasible : Set (t → ℝ) := {g : t → ℝ | g a₀ = 0 ∧ LipschitzWith 1 g}
  have hcompact : IsCompact feasible := by
    simpa [feasible] using anchoredFeasibleSet_isCompact (a₀ := a₀)
  have hnonempty : feasible.Nonempty := by
    refine ⟨fun _ ↦ 0, ?_⟩
    exact ⟨by simp [feasible], LipschitzWith.const' (K := 1) 0⟩
  have hcont :
      ContinuousOn
        (fun g : t → ℝ ↦
          ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t))
        feasible :=
    (continuous_anchoredDualObjective (htfin := htfin) P Q).continuousOn
  obtain ⟨g, hgmem, hgmax⟩ := hcompact.exists_isMaxOn hnonempty hcont
  refine ⟨g, hgmem.1, hgmem.2, ?_⟩
  intro h hh₀ hhLip
  -- Proof comment: the point selected by compactness dominates every other feasible anchored
  -- witness by maximality on the feasible set.
  exact hgmax ⟨hh₀, hhLip⟩

/-- Every coupling on a finite subtype has finite transport cost. -/
private theorem finiteCoupling_cost_lt_top
    {t : Set E} (htfin : t.Finite) {P Q : ProbabilityMeasure t}
    (π : Coupling P Q) :
    ∫⁻ z : t × t, ENNReal.ofReal (dist z.1 z.2)
        ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) < ∞ := by
  classical
  -- Local instance justification (proof-local temporary data): the finite enumeration of this subtype requires a Fintype built from htfin.
  letI : Fintype t := htfin.fintype
  let C : ℝ := ∑ z : t × t, dist z.1 z.2
  have hbound :
      ∀ z : t × t, ENNReal.ofReal (dist z.1 z.2) ≤ ENNReal.ofReal C := by
    intro z
    refine ENNReal.ofReal_le_ofReal ?_
    exact le_trans
      (Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (Finset.mem_univ z))
      le_rfl
  -- Proof comment: the finite transport cost is uniformly bounded by the total distance sum over
  -- the whole finite product space.
  calc
    ∫⁻ z : t × t, ENNReal.ofReal (dist z.1 z.2)
        ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) ≤
        ∫⁻ _ : t × t, ENNReal.ofReal C
          ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
      exact lintegral_mono fun z ↦ hbound z
    _ = ENNReal.ofReal C *
          ((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) Set.univ := by
      rw [lintegral_const]
    _ = ENNReal.ofReal C := by simp
    _ < ∞ := ENNReal.ofReal_lt_top

/-- On a finite metric subtype, the signed integral difference of an anchored 1-Lipschitz potential
is at most the real Wasserstein cost. -/
private theorem anchoredPotential_objective_le_wassersteinDistance
    {t : Set E} (htfin : t.Finite) (a₀ : t) (P Q : ProbabilityMeasure t) {g : t → ℝ}
    (hg₀ : g a₀ = 0) (hgLip : LipschitzWith 1 g) :
    ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t) ≤
      (wassersteinDistance P Q).toReal := by
  -- Local instance justification (proof-local temporary data): finite-type integrability requires a Finite instance built from htfin.
  letI : Finite t := htfin.to_subtype
  have hW_ne_top : wassersteinDistance P Q ≠ ∞ := by
    exact (ne_of_lt (finiteSubtype_wassersteinDistance_lt_top htfin P Q))
  have hdual_le :
      ENNReal.ofReal
          (∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t)) ≤
        wassersteinDistance P Q := by
    rw [wassersteinDistance]
    refine le_sInf ?_
    rintro _ ⟨π, rfl⟩
    have hπcost_lt :
        ∫⁻ z : t × t, ENNReal.ofReal (dist z.1 z.2)
            ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) < ∞ :=
      finiteCoupling_cost_lt_top (htfin := htfin) π
    -- Proof comment: weak duality holds against every coupling separately, so it also holds
    -- against the infimum over all couplings.
    exact (ENNReal.ofReal_le_iff_le_toReal (ne_of_lt hπcost_lt)).2 <|
      lipschitzIntegralDifference_le_couplingCost
        (x₀ := a₀) (P := P) (Q := Q) (π := π.1) π.2 hg₀ hgLip
        MeasureTheory.Integrable.of_finite MeasureTheory.Integrable.of_finite
  -- Proof comment: the finite Wasserstein value is not `∞`, so the `ENNReal` comparison turns
  -- back into the desired real inequality.
  exact (ENNReal.ofReal_le_iff_le_toReal hW_ne_top).1 hdual_le

/-- If a finite transport-potential pair is tight on every positive-mass
edge of a coupling, then its dual objective equals that coupling cost. -/
private theorem supportTightPair_objective_eq_couplingCost
    {t : Set E} (htfin : t.Finite) {P Q : ProbabilityMeasure t}
    (π : Coupling P Q) {u v : t → ℝ}
    (htight :
      ∀ x y, ((π.1 : Measure (t × t)) {(x, y)}) ≠ 0 → u x + v y = dist x y) :
    ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) =
      ∫ z : t × t, dist z.1 z.2 ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
  classical
  -- Local instance justification (proof-local temporary data): the finite enumeration of this subtype requires a Fintype built from htfin.
  letI : Fintype t := htfin.fintype
  rcases π.2 with ⟨hfst, hsnd⟩
  have hIntU : Integrable u (P : Measure t) := MeasureTheory.Integrable.of_finite
  have hIntV : Integrable v (Q : Measure t) := MeasureTheory.Integrable.of_finite
  have hIntUFstMap :
      Integrable u ((((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)).fst)) := by
    rw [hfst]
    exact hIntU
  have hIntVSndMap :
      Integrable v ((((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)).snd)) := by
    rw [hsnd]
    exact hIntV
  have hUAEStronglyMeasurable :
      AEStronglyMeasurable u
        (Measure.map Prod.fst ((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t))) := by
    simpa [Measure.fst] using hIntUFstMap.aestronglyMeasurable
  have hVAEStronglyMeasurable :
      AEStronglyMeasurable v
        (Measure.map Prod.snd ((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t))) := by
    simpa [Measure.snd] using hIntVSndMap.aestronglyMeasurable
  have hIntUFst :
      Integrable (fun z : t × t ↦ u z.1) ((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
    -- Proof comment: transport the integrability of `u` along the first projection of the
    -- coupling.
    simpa [Measure.fst] using hIntUFstMap.comp_measurable measurable_fst
  have hIntVSnd :
      Integrable (fun z : t × t ↦ v z.2) ((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
    -- Proof comment: the second coordinate is handled by the same marginal rewrite.
    simpa [Measure.snd] using hIntVSndMap.comp_measurable measurable_snd
  have hfstIntegral :
      ∫ z : t × t, u z.1 ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) =
        ∫ x, u x ∂(P : Measure t) := by
    -- Proof comment: rewrite the first-coordinate integral under the coupling as the integral
    -- against the first marginal, then use the coupling identity.
    calc
      ∫ z : t × t, u z.1 ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) =
          ∫ x, u x ∂((((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)).fst)) := by
        simpa [Measure.fst] using
          (MeasureTheory.integral_map
            (μ := ((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)))
            measurable_fst.aemeasurable (f := u) hUAEStronglyMeasurable).symm
      _ = ∫ x, u x ∂(P : Measure t) := by rw [hfst]
  have hsndIntegral :
      ∫ z : t × t, v z.2 ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) =
        ∫ y, v y ∂(Q : Measure t) := by
    -- Proof comment: the second marginal gives the same rewrite for `v`.
    calc
      ∫ z : t × t, v z.2 ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) =
          ∫ y, v y ∂((((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)).snd)) := by
        simpa [Measure.snd] using
          (MeasureTheory.integral_map
            (μ := ((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)))
            measurable_snd.aemeasurable (f := v) hVAEStronglyMeasurable).symm
      _ = ∫ y, v y ∂(Q : Measure t) := by rw [hsnd]
  have hpairIntegral :
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) =
        ∫ z : t × t, (u z.1 + v z.2)
          ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
    -- Proof comment: after both marginal rewrites, the pair objective becomes the integral of
    -- the pointwise pair sum along the coupling.
    calc
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) =
          ∫ z : t × t, u z.1 ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) +
            ∫ z : t × t, v z.2 ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
        rw [hfstIntegral, hsndIntegral]
      _ =
          ∫ z : t × t, (u z.1 + v z.2)
            ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
        rw [← MeasureTheory.integral_add hIntUFst hIntVSnd]
  have hcostInt :
      Integrable (fun z : t × t ↦ dist z.1 z.2)
        (((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t))) :=
    MeasureTheory.Integrable.of_finite
  calc
    ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) =
        ∑ z : t × t, (((π.1 : Measure (t × t)).real {z}) * (u z.1 + v z.2)) := by
      rw [hpairIntegral]
      simpa [smul_eq_mul] using
        (MeasureTheory.integral_fintype
          (μ := ((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)))
          (f := fun z : t × t ↦ u z.1 + v z.2)
          (MeasureTheory.Integrable.of_finite :
            Integrable (fun z : t × t ↦ u z.1 + v z.2)
              (((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t))))
          )
    _ = ∑ z : t × t, (((π.1 : Measure (t × t)).real {z}) * dist z.1 z.2) := by
      -- Proof comment: every summand with positive coupling mass is tight by assumption, and
      -- zero-mass summands vanish automatically.
      refine Finset.sum_congr rfl ?_
      intro z hz
      by_cases hmass : ((π.1 : Measure (t × t)) {z}) = 0
      · simp [Measure.real_def, hmass]
      · rw [htight z.1 z.2 (by simpa using hmass)]
    _ =
        ∫ z : t × t, dist z.1 z.2 ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
      simpa [smul_eq_mul] using
        (MeasureTheory.integral_fintype
          (μ := ((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)))
          (f := fun z : t × t ↦ dist z.1 z.2)
          hcostInt).symm

/-- The dual objective of a finite transport-potential pair can be
rewritten as the coupling integral of its pointwise pair sum. -/
private theorem transportPotentialPair_objective_eq_integral_pairSum
    {t : Set E} (htfin : t.Finite) {P Q : ProbabilityMeasure t}
    (π : Coupling P Q) {u v : t → ℝ} :
    ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) =
      ∫ z : t × t, (u z.1 + v z.2)
        ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
  classical
  -- Local instance justification (proof-local temporary data): finite-type integrability uses the Finite instance from htfin.
  letI : Finite t := htfin.to_subtype
  rcases π.2 with ⟨hfst, hsnd⟩
  have hIntU : Integrable u (P : Measure t) := MeasureTheory.Integrable.of_finite
  have hIntV : Integrable v (Q : Measure t) := MeasureTheory.Integrable.of_finite
  have hIntUFstMap :
      Integrable u ((((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)).fst)) := by
    rw [hfst]
    exact hIntU
  have hIntVSndMap :
      Integrable v ((((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)).snd)) := by
    rw [hsnd]
    exact hIntV
  have hUAEStronglyMeasurable :
      AEStronglyMeasurable u
        (Measure.map Prod.fst ((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t))) := by
    simpa [Measure.fst] using hIntUFstMap.aestronglyMeasurable
  have hVAEStronglyMeasurable :
      AEStronglyMeasurable v
        (Measure.map Prod.snd ((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t))) := by
    simpa [Measure.snd] using hIntVSndMap.aestronglyMeasurable
  have hIntUFst :
      Integrable (fun z : t × t ↦ u z.1) ((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
    -- Proof comment: pull the first potential back along the first projection of the coupling.
    simpa [Measure.fst] using hIntUFstMap.comp_measurable measurable_fst
  have hIntVSnd :
      Integrable (fun z : t × t ↦ v z.2) ((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
    -- Proof comment: the same projection rewrite handles the second potential.
    simpa [Measure.snd] using hIntVSndMap.comp_measurable measurable_snd
  have hfstIntegral :
      ∫ z : t × t, u z.1 ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) =
        ∫ x, u x ∂(P : Measure t) := by
    -- Proof comment: rewrite the first-coordinate integral through the first marginal of the
    -- coupling, then apply the coupling identity.
    calc
      ∫ z : t × t, u z.1 ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) =
          ∫ x, u x ∂((((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)).fst)) := by
        simpa [Measure.fst] using
          (MeasureTheory.integral_map
            (μ := ((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)))
            measurable_fst.aemeasurable (f := u) hUAEStronglyMeasurable).symm
      _ = ∫ x, u x ∂(P : Measure t) := by rw [hfst]
  have hsndIntegral :
      ∫ z : t × t, v z.2 ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) =
        ∫ y, v y ∂(Q : Measure t) := by
    -- Proof comment: rewrite the second-coordinate integral through the second marginal.
    calc
      ∫ z : t × t, v z.2 ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) =
          ∫ y, v y ∂((((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)).snd)) := by
        simpa [Measure.snd] using
          (MeasureTheory.integral_map
            (μ := ((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)))
            measurable_snd.aemeasurable (f := v) hVAEStronglyMeasurable).symm
      _ = ∫ y, v y ∂(Q : Measure t) := by rw [hsnd]
  -- Proof comment: after both marginal rewrites, the pair objective is exactly the integral of
  -- the pointwise pair sum along the coupling.
  calc
    ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) =
        ∫ z : t × t, u z.1 ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) +
          ∫ z : t × t, v z.2 ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
      rw [hfstIntegral, hsndIntegral]
    _ =
        ∫ z : t × t, (u z.1 + v z.2)
          ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
      rw [← MeasureTheory.integral_add hIntUFst hIntVSnd]

/-- On a finite subtype, an optimal coupling realizes the real value of
`wassersteinDistance`. -/
private theorem optimalFiniteCoupling_cost_eq_toReal
    {t : Set E} (htfin : t.Finite) (P Q : ProbabilityMeasure t) :
    ∃ πopt : Coupling P Q,
      ∫ z : t × t, dist z.1 z.2 ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) =
        (wassersteinDistance P Q).toReal := by
  classical
  -- Local instance justification (proof-local temporary data): the finite enumeration of this subtype requires a Fintype built from htfin.
  letI : Fintype t := htfin.fintype
  obtain ⟨πopt, hopt⟩ := existsOptimalFiniteCoupling (htfin := htfin) P Q
  let costE : Coupling P Q → ℝ≥0∞ := fun π ↦
    ∫⁻ z : t × t, ENNReal.ofReal (dist z.1 z.2)
      ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t))
  have hcostFinite : ∀ π : Coupling P Q, costE π < ∞ := by
    intro π
    let C : ℝ := ∑ z : t × t, dist z.1 z.2
    have hbound :
        ∀ z : t × t, ENNReal.ofReal (dist z.1 z.2) ≤ ENNReal.ofReal C := by
      intro z
      refine ENNReal.ofReal_le_ofReal ?_
      exact le_trans
        (Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (Finset.mem_univ z))
        le_rfl
    -- Proof comment: every finite coupling cost is bounded by the finite constant obtained by
    -- summing the distance over the whole finite product space.
    calc
      costE π ≤ ∫⁻ _ : t × t, ENNReal.ofReal C
          ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
        exact lintegral_mono fun z ↦ hbound z
      _ = ENNReal.ofReal C *
          ((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) Set.univ := by
        rw [lintegral_const]
      _ = ENNReal.ofReal C := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  have hcostToReal :
      ∀ π : Coupling P Q,
        (costE π).toReal =
          ∫ z : t × t, dist z.1 z.2
            ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
    intro π
    -- Proof comment: the finite-space transport integrand is nonnegative, so its real integral
    -- is the `toReal` of the associated nonnegative Lebesgue integral.
    symm
    exact MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun z ↦ dist_nonneg)
      ((continuous_fst.dist continuous_snd).aestronglyMeasurable)
  have hcostEq :
      ∀ π : Coupling P Q,
        costE π =
          ENNReal.ofReal
            (∫ z : t × t, dist z.1 z.2
              ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t))) := by
    intro π
    -- Proof comment: after proving the cost is finite, the `ENNReal` cost is exactly the
    -- `ofReal` of the ordinary integral.
    calc
      costE π = ENNReal.ofReal ((costE π).toReal) := by
        rw [ENNReal.ofReal_toReal (ne_of_lt (hcostFinite π))]
      _ = ENNReal.ofReal
          (∫ z : t × t, dist z.1 z.2
            ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t))) := by
        rw [hcostToReal π]
  have hcost_le_wasserstein : costE πopt ≤ wassersteinDistance P Q := by
    rw [wassersteinDistance]
    refine le_sInf ?_
    rintro _ ⟨π, rfl⟩
    -- Proof comment: optimality of `πopt` in the real formulation turns into an `ENNReal`
    -- lower-bound statement for the entire coupling-cost range.
    rw [hcostEq πopt]
    change ENNReal.ofReal
        (∫ z : t × t, dist z.1 z.2
          ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t))) ≤ costE π
    rw [hcostEq π]
    exact ENNReal.ofReal_le_ofReal (hopt π)
  have hwasserstein_le_cost : wassersteinDistance P Q ≤ costE πopt := by
    -- Proof comment: the optimal coupling cost is itself one element of the infimum range.
    rw [wassersteinDistance]
    exact sInf_le ⟨πopt, rfl⟩
  refine ⟨πopt, ?_⟩
  -- Proof comment: combine the two infimum inequalities to identify the optimal real cost with
  -- the finite Wasserstein value.
  calc
    ∫ z : t × t, dist z.1 z.2 ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) =
        (costE πopt).toReal := by
      rw [hcostToReal πopt]
    _ = (wassersteinDistance P Q).toReal := by
      rw [le_antisymm hcost_le_wasserstein hwasserstein_le_cost]

/-- Among all feasible finite transport-potential pairs, there is one
whose objective is maximal. -/
private theorem existsMaximizingTransportPotentialPair
    {t : Set E} (htfin : t.Finite) (P Q : ProbabilityMeasure t) :
    ∃ u v : t → ℝ,
      (∀ x y, u x + v y ≤ dist x y) ∧
        ∀ u' v' : t → ℝ, (∀ x y, u' x + v' y ≤ dist x y) →
          ∫ x, u' x ∂(P : Measure t) + ∫ y, v' y ∂(Q : Measure t) ≤
            ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) := by
  classical
  -- Local instance justification (proof-local temporary data): finite-type integrability uses the Finite instance from htfin.
  letI : Finite t := htfin.to_subtype
  let a₀ : t := Classical.choice P.nonempty
  obtain ⟨g, hg₀, hgLip, hgmax⟩ :=
    existsMaximizingAnchoredPotential (htfin := htfin) (a₀ := a₀) P Q
  refine ⟨g, fun y ↦ -g y, ?_, ?_⟩
  · intro x y
    -- Proof comment: the maximizing anchored witness yields a feasible pair via `(g, -g)`
    -- because `1`-Lipschitz continuity rewrites exactly as the transport inequality.
    have hxy : g x ≤ g y + dist x y := by
      simpa using hgLip.le_add_mul x y
    linarith
  · intro u' v' hfeas'
    have hfeasOne : ∀ x y, u' x + v' y ≤ (1 : ℝ) * dist x y := by
      intro x y
      simpa using hfeas' x y
    obtain ⟨h, hhLip, hu'_le, hv'_le⟩ :=
      existsLipschitzPotential_of_transportInequalities
        (htfin := htfin) (α := 1) (hα := zero_le_one) hfeasOne
    have hhLipOne : LipschitzWith 1 h := by
      simpa using hhLip
    obtain ⟨h₀, hh₀, hh₀Lip, hh₀Eq⟩ :=
      anchorShift_integralDifference_eq (htfin := htfin) a₀ P Q hhLipOne
    have hPIntU' : Integrable u' (P : Measure t) := MeasureTheory.Integrable.of_finite
    have hQIntV' : Integrable v' (Q : Measure t) := MeasureTheory.Integrable.of_finite
    have hPIntH : Integrable h (P : Measure t) := MeasureTheory.Integrable.of_finite
    have hQIntH : Integrable h (Q : Measure t) := MeasureTheory.Integrable.of_finite
    have hPmono :
        ∫ x, u' x ∂(P : Measure t) ≤ ∫ x, h x ∂(P : Measure t) := by
      -- Proof comment: the envelope potential dominates the first coordinate of every feasible
      -- pair pointwise, so its integral dominates the first marginal objective.
      refine MeasureTheory.integral_mono hPIntU' hPIntH ?_
      intro x
      exact hu'_le x
    have hQmono :
        ∫ y, v' y ∂(Q : Measure t) ≤ ∫ y, -h y ∂(Q : Measure t) := by
      -- Proof comment: the same envelope bounds the second coordinate by `-h`.
      refine MeasureTheory.integral_mono hQIntV' hQIntH.neg ?_
      intro y
      exact hv'_le y
    have hQnegH :
        ∫ y, -h y ∂(Q : Measure t) = -∫ y, h y ∂(Q : Measure t) := by
      simpa using MeasureTheory.integral_neg (f := h) (μ := (Q : Measure t))
    have hQnegG :
        ∫ y, (-g y) ∂(Q : Measure t) = -∫ y, g y ∂(Q : Measure t) := by
      simpa using MeasureTheory.integral_neg (f := g) (μ := (Q : Measure t))
    have hpair_le_h :
        ∫ x, u' x ∂(P : Measure t) + ∫ y, v' y ∂(Q : Measure t) ≤
          ∫ x, h x ∂(P : Measure t) - ∫ y, h y ∂(Q : Measure t) := by
      -- Proof comment: combining the two pointwise envelope bounds collapses the pair objective
      -- to the single-potential dual objective.
      linarith
    have hh_le_g :
        ∫ x, h x ∂(P : Measure t) - ∫ y, h y ∂(Q : Measure t) ≤
          ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t) := by
      -- Proof comment: after re-anchoring `h` at the chosen base point, maximality of `g`
      -- over anchored `1`-Lipschitz witnesses applies directly.
      have hh₀max :
          ∫ x, h₀ x ∂(P : Measure t) - ∫ y, h₀ y ∂(Q : Measure t) ≤
            ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t) :=
        hgmax h₀ hh₀ hh₀Lip
      rwa [hh₀Eq] at hh₀max
    -- Proof comment: the maximizing anchored witness `g` and the feasible pair `(g, -g)` have
    -- the same objective, so the pair chosen above dominates every feasible competitor.
    linarith

/-- A maximizing feasible finite transport-potential pair induces an
anchored maximizing `1`-Lipschitz potential with the same objective value. -/
private theorem maximizingTransportPotentialPair_inducesAnchoredPotential
    {t : Set E} (htfin : t.Finite) (a₀ : t) (P Q : ProbabilityMeasure t) {u v : t → ℝ}
    (hfeas : ∀ x y, u x + v y ≤ dist x y)
    (hmax :
      ∀ u' v' : t → ℝ, (∀ x y, u' x + v' y ≤ dist x y) →
        ∫ x, u' x ∂(P : Measure t) + ∫ y, v' y ∂(Q : Measure t) ≤
          ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t)) :
    ∃ g : t → ℝ,
      g a₀ = 0 ∧
        LipschitzWith 1 g ∧
        (∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) =
          ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t)) ∧
        (∀ h : t → ℝ, h a₀ = 0 → LipschitzWith 1 h →
          ∫ x, h x ∂(P : Measure t) - ∫ y, h y ∂(Q : Measure t) ≤
            ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t)) := by
  classical
  -- Local instance justification (proof-local temporary data): finite-type integrability uses the Finite instance from htfin.
  letI : Finite t := htfin.to_subtype
  have hfeasOne : ∀ x y, u x + v y ≤ (1 : ℝ) * dist x y := by
    intro x y
    simpa using hfeas x y
  obtain ⟨g, hgLip, hu_le, hv_le⟩ :=
    existsLipschitzPotential_of_transportInequalities
      (htfin := htfin) (α := 1) (hα := zero_le_one) hfeasOne
  have hgLipOne : LipschitzWith 1 g := by
    simpa using hgLip
  have hPIntU : Integrable u (P : Measure t) := MeasureTheory.Integrable.of_finite
  have hQIntV : Integrable v (Q : Measure t) := MeasureTheory.Integrable.of_finite
  have hPIntG : Integrable g (P : Measure t) := MeasureTheory.Integrable.of_finite
  have hQIntG : Integrable g (Q : Measure t) := MeasureTheory.Integrable.of_finite
  have hPmono :
      ∫ x, u x ∂(P : Measure t) ≤ ∫ x, g x ∂(P : Measure t) := by
    -- Proof comment: the transport envelope dominates the first potential pointwise.
    refine MeasureTheory.integral_mono hPIntU hPIntG ?_
    intro x
    exact hu_le x
  have hQmono :
      ∫ y, v y ∂(Q : Measure t) ≤ ∫ y, -g y ∂(Q : Measure t) := by
    -- Proof comment: the same envelope bounds the second potential above by `-g`.
    refine MeasureTheory.integral_mono hQIntV hQIntG.neg ?_
    intro y
    exact hv_le y
  have hQnegG :
      ∫ y, -g y ∂(Q : Measure t) = -∫ y, g y ∂(Q : Measure t) := by
    simpa using MeasureTheory.integral_neg (f := g) (μ := (Q : Measure t))
  have hpair_le_g :
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) ≤
        ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t) := by
    -- Proof comment: integrating the envelope bounds turns the pair objective into the
    -- single-potential objective of `g`.
    linarith
  have hgfeas :
      ∀ x y, g x + (-g y) ≤ dist x y := by
    intro x y
    have hxy : g x ≤ g y + dist x y := by
      simpa using hgLipOne.le_add_mul x y
    linarith
  have hg_pair_le :
      ∫ x, g x ∂(P : Measure t) + ∫ y, (-g y) ∂(Q : Measure t) ≤
        ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) :=
    hmax g (fun y ↦ -g y) hgfeas
  have hobjEqG :
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) =
        ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t) := by
    -- Proof comment: maximality of the original pair forces equality with the envelope pair.
    linarith
  obtain ⟨g₀, hg₀, hg₀Lip, hg₀Eq⟩ :=
    anchorShift_integralDifference_eq (htfin := htfin) a₀ P Q hgLipOne
  have hobjEqG₀ :
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) =
        ∫ x, g₀ x ∂(P : Measure t) - ∫ y, g₀ y ∂(Q : Measure t) := by
    -- Proof comment: re-anchoring the maximizing envelope leaves its signed objective unchanged.
    rw [hobjEqG]
    exact hg₀Eq.symm
  refine ⟨g₀, hg₀, hg₀Lip, hobjEqG₀, ?_⟩
  intro h hh₀ hhLip
  have hhfeas :
      ∀ x y, h x + (-h y) ≤ dist x y := by
    intro x y
    have hxy : h x ≤ h y + dist x y := by
      simpa using hhLip.le_add_mul x y
    linarith
  have hhmax :
      ∫ x, h x ∂(P : Measure t) + ∫ y, (-h y) ∂(Q : Measure t) ≤
        ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) :=
    hmax h (fun y ↦ -h y) hhfeas
  have hQnegH :
      ∫ y, (-h y) ∂(Q : Measure t) = -∫ y, h y ∂(Q : Measure t) := by
    simpa using MeasureTheory.integral_neg (f := h) (μ := (Q : Measure t))
  -- Proof comment: every anchored `1`-Lipschitz witness defines a feasible pair `(h, -h)`,
  -- so pair maximality turns into anchored dual maximality.
  linarith

/-- A feasible pair of finite transport potentials attaining the Wasserstein cost gives an anchored
1-Lipschitz potential with the same objective value. -/
private theorem existsExactAnchoredPotential_of_transportPotentialPair
    {t : Set E} (htfin : t.Finite) (a₀ : t) (P Q : ProbabilityMeasure t)
    {u v : t → ℝ}
    (hfeas : ∀ x y, u x + v y ≤ dist x y)
    (hobj :
      (wassersteinDistance P Q).toReal =
        ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t)) :
    ∃ g : t → ℝ,
      g a₀ = 0 ∧
        LipschitzWith 1 g ∧
        (wassersteinDistance P Q).toReal =
          ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t) := by
  classical
  -- Local instance justification (proof-local temporary data): finite-type integrability uses the Finite instance from htfin.
  letI : Finite t := htfin.to_subtype
  have hPIntU : Integrable u (P : Measure t) := MeasureTheory.Integrable.of_finite
  have hQIntV : Integrable v (Q : Measure t) := MeasureTheory.Integrable.of_finite
  have hfeasOne : ∀ x y, u x + v y ≤ (1 : ℝ) * dist x y := by
    intro x y
    simpa using hfeas x y
  obtain ⟨g, hgLip, hu_le, hv_le⟩ :=
    existsLipschitzPotential_of_transportInequalities
      (htfin := htfin) (α := 1) (hα := zero_le_one) hfeasOne
  have hgLipOne : LipschitzWith 1 g := by
    -- Proof comment: the envelope theorem is already normalized to the transport inequality with
    -- coefficient `1`, so it returns a `1`-Lipschitz witness.
    simpa using hgLip
  have hPIntG : Integrable g (P : Measure t) := MeasureTheory.Integrable.of_finite
  have hQIntG : Integrable g (Q : Measure t) := MeasureTheory.Integrable.of_finite
  have hPmono :
      ∫ x, u x ∂(P : Measure t) ≤ ∫ x, g x ∂(P : Measure t) := by
    -- Proof comment: the envelope dominates the first transport potential pointwise.
    refine MeasureTheory.integral_mono hPIntU hPIntG ?_
    intro x
    exact hu_le x
  have hQmono :
      ∫ y, v y ∂(Q : Measure t) ≤ ∫ y, -g y ∂(Q : Measure t) := by
    -- Proof comment: the same envelope bounds the second transport potential above by `-g`.
    refine MeasureTheory.integral_mono hQIntV hQIntG.neg ?_
    intro y
    exact hv_le y
  have hQneg :
      ∫ y, -g y ∂(Q : Measure t) = -∫ y, g y ∂(Q : Measure t) := by
    -- Proof comment: rewrite the second envelope bound into the signed dual objective.
    simpa using MeasureTheory.integral_neg (f := g) (μ := (Q : Measure t))
  have hpair_le_g :
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) ≤
        ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t) := by
    -- Proof comment: combining the two monotonicity inequalities upgrades the pair objective to
    -- the single-potential objective of the envelope.
    linarith
  obtain ⟨g₀, hg₀, hg₀Lip, hg₀Eq⟩ :=
    anchorShift_integralDifference_eq (htfin := htfin) a₀ P Q hgLipOne
  have hg₀_le :
      ∫ x, g₀ x ∂(P : Measure t) - ∫ x, g₀ x ∂(Q : Measure t) ≤
        (wassersteinDistance P Q).toReal :=
    anchoredPotential_objective_le_wassersteinDistance
      (htfin := htfin) (a₀ := a₀) (P := P) (Q := Q) hg₀ hg₀Lip
  have hg₀_ge :
      (wassersteinDistance P Q).toReal ≤
        ∫ x, g₀ x ∂(P : Measure t) - ∫ x, g₀ x ∂(Q : Measure t) := by
    -- Proof comment: the anchored translate keeps the envelope objective, and that objective
    -- dominates the exact pair value by the pointwise envelope bounds.
    rw [hg₀Eq]
    linarith [hobj, hpair_le_g]
  refine ⟨g₀, hg₀, hg₀Lip, ?_⟩
  exact le_antisymm hg₀_ge hg₀_le

/-- The objective of a feasible pair of finite transport potentials is at most the transport
cost of any coupling of the prescribed marginals. -/
private theorem transportPotentialPair_objective_le_couplingCost
    {t : Set E} (htfin : t.Finite) {P Q : ProbabilityMeasure t}
    (π : Coupling P Q) {u v : t → ℝ}
    (hfeas : ∀ x y, u x + v y ≤ dist x y) :
    ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) ≤
      ∫ z : t × t, dist z.1 z.2
        ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
  classical
  -- Local instance justification (proof-local temporary data): finite-type integrability uses the Finite instance from htfin.
  letI : Finite t := htfin.to_subtype
  have hpairIntegral :
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) =
        ∫ z : t × t, (u z.1 + v z.2)
          ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) :=
    transportPotentialPair_objective_eq_integral_pairSum
      (htfin := htfin) (π := π)
  have hpairInt :
      Integrable (fun z : t × t ↦ u z.1 + v z.2)
        (((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t))) :=
    MeasureTheory.Integrable.of_finite
  have hcostInt :
      Integrable (fun z : t × t ↦ dist z.1 z.2)
        (((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t))) :=
    MeasureTheory.Integrable.of_finite
  -- Proof comment: rewrite the pair objective through the coupling, then compare the two
  -- integrands pointwise using feasibility.
  calc
    ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) =
        ∫ z : t × t, (u z.1 + v z.2)
          ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := hpairIntegral
    _ ≤
        ∫ z : t × t, dist z.1 z.2
          ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
      refine MeasureTheory.integral_mono hpairInt hcostInt ?_
      intro z
      exact hfeas z.1 z.2

/-- If a feasible finite transport-potential pair already realizes the
cost of a coupling, then every positive-mass atom of that coupling is tight. -/
private theorem exactTransportPotentialPair_tight_on_positiveMass
    {t : Set E} (htfin : t.Finite) {P Q : ProbabilityMeasure t}
    (π : Coupling P Q) {u v : t → ℝ}
    (hfeas : ∀ x y, u x + v y ≤ dist x y)
    (hobj :
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) =
        ∫ z : t × t, dist z.1 z.2
          ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t))) :
    ∀ x y, ((π.1 : Measure (t × t)) {(x, y)}) ≠ 0 → u x + v y = dist x y := by
  classical
  -- Local instance justification (proof-local temporary data): the finite enumeration of this subtype requires a Fintype built from htfin.
  letI : Fintype t := htfin.fintype
  let gap : t × t → ℝ := fun z ↦ dist z.1 z.2 - (u z.1 + v z.2)
  have hgap_nonneg : ∀ z : t × t, 0 ≤ gap z := by
    intro z
    dsimp [gap]
    linarith [hfeas z.1 z.2]
  have hpairIntegral :
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) =
        ∫ z : t × t, (u z.1 + v z.2)
          ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) :=
    transportPotentialPair_objective_eq_integral_pairSum (htfin := htfin) (π := π)
  have hgapInt :
      Integrable gap (((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t))) :=
    MeasureTheory.Integrable.of_finite
  have hgapIntegralZero :
      ∫ z : t × t, gap z ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) = 0 := by
    have hcostInt :
        Integrable (fun z : t × t ↦ dist z.1 z.2)
          (((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t))) :=
      MeasureTheory.Integrable.of_finite
    have hpairInt :
        Integrable (fun z : t × t ↦ u z.1 + v z.2)
          (((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t))) :=
      MeasureTheory.Integrable.of_finite
    -- Proof comment: the slack is nonnegative everywhere, and exact objective equality forces its
    -- integral against the cost-realizing coupling to vanish.
    calc
      ∫ z : t × t, gap z ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) =
          ∫ z : t × t, dist z.1 z.2
            ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) -
            ∫ z : t × t, (u z.1 + v z.2)
              ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
        rw [show gap = fun z : t × t ↦ dist z.1 z.2 - (u z.1 + v z.2) by rfl]
        rw [MeasureTheory.integral_sub hcostInt hpairInt]
      _ = 0 := by
        linarith [hobj, hpairIntegral]
  have hsumZero :
      ∑ z : t × t, (((π.1 : Measure (t × t)).real {z}) * gap z) = 0 := by
    -- Proof comment: on the finite subtype, the zero integral is exactly a finite weighted sum of
    -- the nonnegative pointwise slack terms.
    calc
      ∑ z : t × t, (((π.1 : Measure (t × t)).real {z}) * gap z) =
          ∫ z : t × t, gap z ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
        simpa [smul_eq_mul] using
          (MeasureTheory.integral_fintype
            (μ := ((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)))
            (f := gap) hgapInt).symm
      _ = 0 := hgapIntegralZero
  intro x y hmass
  have hcoeff_pos : 0 < ((π.1 : Measure (t × t)).real {(x, y)}) := by
    exact ENNReal.toReal_pos hmass (measure_ne_top _ _)
  have hterm_nonneg :
      0 ≤ (((π.1 : Measure (t × t)).real {(x, y)}) * gap (x, y)) := by
    exact mul_nonneg hcoeff_pos.le (hgap_nonneg (x, y))
  have hterm_le :
      (((π.1 : Measure (t × t)).real {(x, y)}) * gap (x, y)) ≤
        ∑ z : t × t, (((π.1 : Measure (t × t)).real {z}) * gap z) := by
    exact Finset.single_le_sum
      (f := fun z : t × t ↦ (((π.1 : Measure (t × t)).real {z}) * gap z))
      (fun z _ ↦ mul_nonneg (by simp [Measure.real_def]) (hgap_nonneg z))
      (Finset.mem_univ (x, y))
  have hterm_zero :
      (((π.1 : Measure (t × t)).real {(x, y)}) * gap (x, y)) = 0 := by
    have hterm_nonpos :
        (((π.1 : Measure (t × t)).real {(x, y)}) * gap (x, y)) ≤ 0 := by
      calc
        (((π.1 : Measure (t × t)).real {(x, y)}) * gap (x, y)) ≤
            ∑ z : t × t, (((π.1 : Measure (t × t)).real {z}) * gap z) := hterm_le
        _ = 0 := hsumZero
    exact le_antisymm hterm_nonpos hterm_nonneg
  have hgap_zero : gap (x, y) = 0 := by
    rcases mul_eq_zero.mp hterm_zero with hcoeff_zero | hgap_zero
    · exact False.elim (hcoeff_pos.ne' hcoeff_zero)
    · exact hgap_zero
  -- Proof comment: a positive singleton mass forces the corresponding nonnegative slack term to
  -- vanish, hence the transport inequality is tight on that atom.
  dsimp [gap] at hgap_zero
  linarith

/-- If a feasible pair falls strictly below the cost of a coupling, then
some positive-mass atom of that coupling must carry strict slack. -/
private theorem positiveMassSlackAtom_of_objective_lt_cost
    {t : Set E} (htfin : t.Finite) {P Q : ProbabilityMeasure t}
    (π : Coupling P Q) {u v : t → ℝ}
    (hfeas : ∀ x y, u x + v y ≤ dist x y)
    (hgap :
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) <
        ∫ z : t × t, dist z.1 z.2
          ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t))) :
    ∃ x y, ((π.1 : Measure (t × t)) {(x, y)}) ≠ 0 ∧ u x + v y < dist x y := by
  classical
  by_contra hnoSlack
  push Not at hnoSlack
  have htight :
      ∀ x y, ((π.1 : Measure (t × t)) {(x, y)}) ≠ 0 → u x + v y = dist x y := by
    intro x y hmass
    -- Proof comment: if every positive-mass atom avoids strict slack, feasibility forces equality
    -- on all atoms seen by the coupling.
    have hge : dist x y ≤ u x + v y := hnoSlack x y hmass
    linarith [hfeas x y, hge]
  have hobjEq :
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) =
        ∫ z : t × t, dist z.1 z.2
          ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) :=
    supportTightPair_objective_eq_couplingCost (htfin := htfin) (π := π) htight
  -- Proof comment: without a slack atom, the pair objective would already equal the coupling
  -- cost, contradicting the assumed strict gap.
  linarith

/-- On a finite probability space, equality of integrals under a
pointwise order forces equality at each positive-mass atom. -/
private theorem eq_on_positiveAtoms_of_integral_eq
    {t : Set E} (htfin : t.Finite) {μ : ProbabilityMeasure t} {f g : t → ℝ}
    (hfg : ∀ x, f x ≤ g x)
    (hintEq : ∫ x, f x ∂(μ : Measure t) = ∫ x, g x ∂(μ : Measure t)) :
    ∀ x, ((μ : Measure t) {x}) ≠ 0 → f x = g x := by
  classical
  -- Local instance justification (proof-local temporary data): the finite enumeration of this subtype requires a Fintype built from htfin.
  letI : Fintype t := htfin.fintype
  let gap : t → ℝ := fun x ↦ g x - f x
  have hgap_nonneg : ∀ x, 0 ≤ gap x := by
    intro x
    dsimp [gap]
    linarith [hfg x]
  have hgapInt : Integrable gap (μ : Measure t) := MeasureTheory.Integrable.of_finite
  have hgapIntegralZero : ∫ x, gap x ∂(μ : Measure t) = 0 := by
    have hIntF : Integrable f (μ : Measure t) := MeasureTheory.Integrable.of_finite
    have hIntG : Integrable g (μ : Measure t) := MeasureTheory.Integrable.of_finite
    -- Proof comment: the nonnegative pointwise gap has zero integral because the two endpoint
    -- integrals agree.
    calc
      ∫ x, gap x ∂(μ : Measure t) =
          ∫ x, g x ∂(μ : Measure t) - ∫ x, f x ∂(μ : Measure t) := by
        simp [gap, MeasureTheory.integral_sub hIntG hIntF]
      _ = 0 := by linarith
  have hsumZero :
      ∑ x : t, (((μ : Measure t).real {x}) * gap x) = 0 := by
    -- Proof comment: on the finite subtype, the zero integral is the weighted sum of the
    -- singleton masses times the nonnegative gap.
    calc
      ∑ x : t, (((μ : Measure t).real {x}) * gap x) =
          ∫ x, gap x ∂(μ : Measure t) := by
        simpa [smul_eq_mul] using
          (MeasureTheory.integral_fintype (μ := (μ : Measure t)) (f := gap) hgapInt).symm
      _ = 0 := hgapIntegralZero
  intro x hx
  have hcoeff_pos : 0 < ((μ : Measure t).real {x}) := by
    exact ENNReal.toReal_pos hx (measure_ne_top _ _)
  have hterm_nonneg :
      0 ≤ (((μ : Measure t).real {x}) * gap x) := by
    exact mul_nonneg hcoeff_pos.le (hgap_nonneg x)
  have hterm_le :
      (((μ : Measure t).real {x}) * gap x) ≤
        ∑ z : t, (((μ : Measure t).real {z}) * gap z) := by
    exact Finset.single_le_sum
      (f := fun z : t ↦ (((μ : Measure t).real {z}) * gap z))
      (fun z _ ↦ mul_nonneg measureReal_nonneg (hgap_nonneg z))
      (Finset.mem_univ x)
  have hterm_zero :
      (((μ : Measure t).real {x}) * gap x) = 0 := by
    have hterm_nonpos :
        (((μ : Measure t).real {x}) * gap x) ≤ 0 := by
      calc
        (((μ : Measure t).real {x}) * gap x) ≤
            ∑ z : t, (((μ : Measure t).real {z}) * gap z) := hterm_le
        _ = 0 := hsumZero
    exact le_antisymm hterm_nonpos hterm_nonneg
  have hgap_zero : gap x = 0 := by
    rcases mul_eq_zero.mp hterm_zero with hcoeff_zero | hgap_zero
    · exact False.elim ((ne_of_gt hcoeff_pos) hcoeff_zero)
    · exact hgap_zero
  -- Proof comment: a positive singleton mass cannot support a strictly positive gap term, so the
  -- pointwise order is an equality on that atom.
  dsimp [gap] at hgap_zero
  linarith

/-- A positive-mass atom of a coupling forces positive singleton mass in
both marginals. -/
private theorem coupling_positiveAtom_gives_positiveMarginals
    {t : Set E} (htfin : t.Finite) {P Q : ProbabilityMeasure t}
    (π : Coupling P Q) {x y : t}
    (hxy : ((π.1 : Measure (t × t)) {(x, y)}) ≠ 0) :
    ((P : Measure t) {x}) ≠ 0 ∧ ((Q : Measure t) {y}) ≠ 0 := by
  classical
  -- Local instance justification (proof-local temporary data): the finite enumeration of this subtype requires a Fintype built from htfin.
  letI : Fintype t := htfin.fintype
  rcases π.2 with ⟨hfst, hsnd⟩
  have hrow :
      ∑ b : t, ((π.1 : Measure (t × t)) {(x, b)}) = ((P : Measure t) {x}) := by
    -- Proof comment: the first marginal singleton mass is the row sum through `x`.
    have hfstSingleton := congrArg (fun μ : Measure t ↦ μ {x}) hfst
    simpa [Measure.fst_apply, MeasureTheory.measure_preimage_fst_singleton_eq_sum] using
      hfstSingleton
  have hcol :
      ∑ a : t, ((π.1 : Measure (t × t)) {(a, y)}) = ((Q : Measure t) {y}) := by
    -- Proof comment: the second marginal singleton mass is the column sum through `y`.
    have hsndSingleton := congrArg (fun μ : Measure t ↦ μ {y}) hsnd
    simpa [Measure.snd_apply, MeasureTheory.measure_preimage_snd_singleton_eq_sum] using
      hsndSingleton
  constructor
  · intro hPx
    have hsingle_le :
        ((π.1 : Measure (t × t)) {(x, y)}) ≤
          ∑ b : t, ((π.1 : Measure (t × t)) {(x, b)}) := by
      exact Finset.single_le_sum
        (f := fun b : t ↦ ((π.1 : Measure (t × t)) {(x, b)}))
        (fun _ _ ↦ by simp)
        (Finset.mem_univ y)
    have hzero : ((π.1 : Measure (t × t)) {(x, y)}) = 0 := by
      refine le_antisymm ?_ bot_le
      calc
        ((π.1 : Measure (t × t)) {(x, y)}) ≤
            ∑ b : t, ((π.1 : Measure (t × t)) {(x, b)}) := hsingle_le
        _ = 0 := by simpa [hPx] using hrow
    exact hxy hzero
  · intro hQy
    have hsingle_le :
        ((π.1 : Measure (t × t)) {(x, y)}) ≤
          ∑ a : t, ((π.1 : Measure (t × t)) {(a, y)}) := by
      exact Finset.single_le_sum
        (f := fun a : t ↦ ((π.1 : Measure (t × t)) {(a, y)}))
        (fun _ _ ↦ by simp)
        (Finset.mem_univ x)
    have hzero : ((π.1 : Measure (t × t)) {(x, y)}) = 0 := by
      refine le_antisymm ?_ bot_le
      calc
        ((π.1 : Measure (t × t)) {(x, y)}) ≤
            ∑ a : t, ((π.1 : Measure (t × t)) {(a, y)}) := hsingle_le
        _ = 0 := by simpa [hQy] using hcol
    exact hxy hzero

/-- The transport envelope of a maximizing feasible pair agrees with the
pair on every positive-mass marginal atom. -/
private theorem transportEnvelope_eq_on_positiveMarginals
    {t : Set E} (htfin : t.Finite) (P Q : ProbabilityMeasure t) {u v : t → ℝ}
    (hfeas : ∀ x y, u x + v y ≤ dist x y)
    (hmax :
      ∀ u' v' : t → ℝ, (∀ x y, u' x + v' y ≤ dist x y) →
        ∫ x, u' x ∂(P : Measure t) + ∫ y, v' y ∂(Q : Measure t) ≤
          ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t)) :
    ∃ g : t → ℝ,
      LipschitzWith 1 g ∧
        (∀ x, u x ≤ g x) ∧
        (∀ y, v y ≤ -g y) ∧
        (∀ x, ((P : Measure t) {x}) ≠ 0 → u x = g x) ∧
        (∀ y, ((Q : Measure t) {y}) ≠ 0 → v y = -g y) ∧
        (∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) =
          ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t)) := by
  classical
  -- Local instance justification (proof-local temporary data): finite-type integrability uses the Finite instance from htfin.
  letI : Finite t := htfin.to_subtype
  have hfeasOne : ∀ x y, u x + v y ≤ (1 : ℝ) * dist x y := by
    intro x y
    simpa using hfeas x y
  obtain ⟨g, hgLip, hu_le, hv_le⟩ :=
    existsLipschitzPotential_of_transportInequalities
      (htfin := htfin) (α := 1) (hα := zero_le_one) hfeasOne
  have hgLipOne : LipschitzWith 1 g := by
    simpa using hgLip
  have hgfeas : ∀ x y, g x + (-g y) ≤ dist x y := by
    intro x y
    -- Proof comment: a `1`-Lipschitz witness defines the feasible pair `(g, -g)`.
    have hxy : g x ≤ g y + dist x y := by
      simpa using hgLipOne.le_add_mul x y
    linarith
  have hPIntU : Integrable u (P : Measure t) := MeasureTheory.Integrable.of_finite
  have hQIntV : Integrable v (Q : Measure t) := MeasureTheory.Integrable.of_finite
  have hPIntG : Integrable g (P : Measure t) := MeasureTheory.Integrable.of_finite
  have hQIntG : Integrable g (Q : Measure t) := MeasureTheory.Integrable.of_finite
  have hPmono :
      ∫ x, u x ∂(P : Measure t) ≤ ∫ x, g x ∂(P : Measure t) := by
    -- Proof comment: the transport envelope dominates the first potential pointwise.
    refine MeasureTheory.integral_mono hPIntU hPIntG ?_
    intro x
    exact hu_le x
  have hQmono :
      ∫ y, v y ∂(Q : Measure t) ≤ ∫ y, -g y ∂(Q : Measure t) := by
    -- Proof comment: the same envelope bounds the second potential above by `-g`.
    refine MeasureTheory.integral_mono hQIntV hQIntG.neg ?_
    intro y
    exact hv_le y
  have hpair_le_env :
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) ≤
        ∫ x, g x ∂(P : Measure t) + ∫ y, -g y ∂(Q : Measure t) := by
    linarith
  have henv_le_pair :
      ∫ x, g x ∂(P : Measure t) + ∫ y, -g y ∂(Q : Measure t) ≤
        ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) :=
    hmax g (fun y ↦ -g y) hgfeas
  have hsumEq :
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) =
        ∫ x, g x ∂(P : Measure t) + ∫ y, -g y ∂(Q : Measure t) := by
    exact le_antisymm hpair_le_env henv_le_pair
  have hIntUEq :
      ∫ x, u x ∂(P : Measure t) = ∫ x, g x ∂(P : Measure t) := by
    -- Proof comment: since both coordinatewise monotonicity inequalities sum to equality, the
    -- first-coordinate inequality is itself an equality.
    linarith [hPmono, hQmono, hsumEq]
  have hIntVEq :
      ∫ y, v y ∂(Q : Measure t) = ∫ y, -g y ∂(Q : Measure t) := by
    -- Proof comment: the same equality-of-sums argument forces equality on the second marginal.
    linarith [hPmono, hQmono, hsumEq]
  have hQneg :
      ∫ y, -g y ∂(Q : Measure t) = -∫ y, g y ∂(Q : Measure t) := by
    simpa using MeasureTheory.integral_neg (f := g) (μ := (Q : Measure t))
  refine ⟨g, hgLipOne, hu_le, hv_le, ?_, ?_, ?_⟩
  · exact eq_on_positiveAtoms_of_integral_eq (htfin := htfin) (μ := P) hu_le hIntUEq
  · exact eq_on_positiveAtoms_of_integral_eq (htfin := htfin) (μ := Q) hv_le hIntVEq
  · -- Proof comment: the maximizing pair and its transport envelope have the same signed
    -- objective once both marginal inequalities are known to be sharp.
    linarith [hsumEq, hQneg]

/-- The cut-style left shift raises `u` by `ε` exactly on `A`. -/
private def shiftedTransportPotentialLeft
    {t : Set E} (A : Set t) (u : t → ℝ) (ε : ℝ) : t → ℝ :=
  fun x ↦ @ite ℝ (x ∈ A) (Classical.decPred A x) (u x + ε) (u x)

/-- The cut-style right shift lowers `v` by `ε` exactly on `B`. -/
private def shiftedTransportPotentialRight
    {t : Set E} (B : Set t) (v : t → ℝ) (ε : ℝ) : t → ℝ :=
  fun y ↦ @ite ℝ (y ∈ B) (Classical.decPred B y) (v y - ε) (v y)

/-- Raising `u` on `A` and lowering `v` on `B` preserves feasibility as
soon as the shifted inequality is checked on the only new cross-term `A × Bᶜ`. -/
private theorem shiftedTransportPotentialPair_feasible
    {t : Set E} {u v : t → ℝ} {A B : Set t} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hfeas : ∀ x y, u x + v y ≤ dist x y)
    (hcross : ∀ x ∈ A, ∀ y ∉ B, u x + v y + ε ≤ dist x y) :
    ∀ x y,
      shiftedTransportPotentialLeft A u ε x +
          shiftedTransportPotentialRight B v ε y ≤
        dist x y := by
  intro x y
  -- Proof comment: after splitting by membership in `A` and `B`, only the `A × Bᶜ` branch uses
  -- the strengthened cross-inequality; the remaining branches collapse to the original
  -- feasibility bound.
  classical
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ B
    · simpa [shiftedTransportPotentialLeft, shiftedTransportPotentialRight, hx, hy] using
        hfeas x y
    · have hxy : u x + v y + ε ≤ dist x y := hcross x hx y hy
      simpa [shiftedTransportPotentialLeft, shiftedTransportPotentialRight, hx, hy, add_assoc,
        add_left_comm, add_comm] using hxy
  · by_cases hy : y ∈ B
    · have hxy : u x + v y ≤ dist x y := hfeas x y
      have hsub : u x + (v y - ε) ≤ u x + v y := by
        linarith
      simpa [shiftedTransportPotentialLeft, shiftedTransportPotentialRight, hx, hy] using
        le_trans hsub hxy
    · simpa [shiftedTransportPotentialLeft, shiftedTransportPotentialRight, hx, hy] using
        hfeas x y

/-- The cut-style shift changes the finite dual objective by exactly
`ε * (P(A) - Q(B))`. -/
private theorem shiftedTransportPotentialPair_objective_eq
    {t : Set E} (htfin : t.Finite) {P Q : ProbabilityMeasure t}
    {u v : t → ℝ} {A B : Set t} {ε : ℝ} :
    ∫ x, shiftedTransportPotentialLeft A u ε x ∂(P : Measure t) +
        ∫ y, shiftedTransportPotentialRight B v ε y ∂(Q : Measure t) =
      (∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t)) +
        ε * (((P : Measure t).real A) - ((Q : Measure t).real B)) := by
  classical
  -- Local instance justification (proof-local temporary data): finite-type integrability uses the Finite instance from htfin.
  letI : Finite t := htfin.to_subtype
  have hAmeas : MeasurableSet A := (Set.toFinite A).measurableSet
  have hBmeas : MeasurableSet B := (Set.toFinite B).measurableSet
  have hshiftU :
      shiftedTransportPotentialLeft A u ε =
        fun x : t ↦ u x + A.indicator (fun _ : t ↦ ε) x := by
    funext x
    by_cases hx : x ∈ A
    · simp [shiftedTransportPotentialLeft, hx, Set.indicator_of_mem]
    · simp [shiftedTransportPotentialLeft, hx, Set.indicator_of_notMem]
  have hshiftV :
      shiftedTransportPotentialRight B v ε =
        fun y : t ↦ v y + B.indicator (fun _ : t ↦ -ε) y := by
    funext y
    by_cases hy : y ∈ B
    · simp [shiftedTransportPotentialRight, hy, Set.indicator_of_mem, sub_eq_add_neg, add_assoc]
    · simp [shiftedTransportPotentialRight, hy, Set.indicator_of_notMem]
  have hIntU :
      Integrable u (P : Measure t) := MeasureTheory.Integrable.of_finite
  have hIntV :
      Integrable v (Q : Measure t) := MeasureTheory.Integrable.of_finite
  have hIntA :
      Integrable (A.indicator (fun _ : t ↦ ε)) (P : Measure t) := by
    exact MeasureTheory.Integrable.of_finite
  have hIntB :
      Integrable (B.indicator (fun _ : t ↦ -ε)) (Q : Measure t) := by
    exact MeasureTheory.Integrable.of_finite
  have hAint :
      ∫ x, A.indicator (fun _ : t ↦ ε) x ∂(P : Measure t) =
        (P : Measure t).real A * ε := by
    -- Proof comment: the indicator contribution is the constant `ε` weighted by the `P`-mass of
    -- the cut set `A`.
    simpa [smul_eq_mul] using
      (MeasureTheory.integral_indicator_const (μ := (P : Measure t)) (s := A) (e := ε) hAmeas)
  have hBint :
      ∫ y, B.indicator (fun _ : t ↦ -ε) y ∂(Q : Measure t) =
        (Q : Measure t).real B * (-ε) := by
    -- Proof comment: the second shift contributes the negative constant `-ε` weighted by the
    -- `Q`-mass of the cut set `B`.
    simpa [smul_eq_mul] using
      (MeasureTheory.integral_indicator_const (μ := (Q : Measure t)) (s := B) (e := -ε) hBmeas)
  -- Proof comment: after rewriting both shifted coordinates as base terms plus indicator
  -- corrections, the finite objective change is a direct linearity calculation.
  rw [hshiftU, hshiftV, MeasureTheory.integral_add hIntU hIntA,
    MeasureTheory.integral_add hIntV hIntB, hAint, hBint]
  ring

/-- A cut with positive cross slack and larger `P`-mass than `Q`-mass
contradicts maximality of a feasible transport-potential pair. -/
private theorem cutGap_contradictsTransportPotentialMaximality
    {t : Set E} (htfin : t.Finite) {P Q : ProbabilityMeasure t}
    {u v : t → ℝ} (hfeas : ∀ x y, u x + v y ≤ dist x y)
    (hmax :
      ∀ u' v' : t → ℝ, (∀ x y, u' x + v' y ≤ dist x y) →
        ∫ x, u' x ∂(P : Measure t) + ∫ y, v' y ∂(Q : Measure t) ≤
          ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t))
    {A B : Set t}
    (hmassGap : ((Q : Measure t).real B) < ((P : Measure t).real A))
    (hcrossSlack : ∀ x ∈ A, ∀ y ∉ B, u x + v y < dist x y) :
    False := by
  classical
  -- Local instance justification (proof-local temporary data): the finite enumeration of this subtype requires a Fintype built from htfin.
  letI : Fintype t := htfin.fintype
  have hA_nonempty : A.Nonempty := by
    by_contra hA
    have hAeq : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
    have hQ_nonneg : 0 ≤ ((Q : Measure t).real B) := measureReal_nonneg
    have : ¬ ((Q : Measure t).real B < 0) := not_lt.mpr hQ_nonneg
    exact this (by simpa [hAeq] using hmassGap)
  have hB_ne_univ : B ≠ Set.univ := by
    intro hB
    have hPA_le_one : ((P : Measure t).real A) ≤ 1 := by
      simpa using (measureReal_le_one (μ := (P : Measure t)) (s := A))
    have hQB_eq_one : ((Q : Measure t).real B) = 1 := by
      simpa [hB] using (show ((Q : Measure t).real Set.univ) = 1 by simp)
    have hPA_gt_one : 1 < ((P : Measure t).real A) := by
      simpa [hQB_eq_one] using hmassGap
    exact (not_lt_of_ge hPA_le_one) hPA_gt_one
  have hBcompl_nonempty : Set.Nonempty Bᶜ := Set.nonempty_compl.mpr hB_ne_univ
  obtain ⟨x₀, hx₀A⟩ := hA_nonempty
  obtain ⟨y₀, hy₀B⟩ := hBcompl_nonempty
  let crossPairs : Finset (t × t) := Finset.univ.filter fun z ↦ z.1 ∈ A ∧ z.2 ∉ B
  have hcrossPairs_nonempty : crossPairs.Nonempty := by
    refine ⟨(x₀, y₀), ?_⟩
    change (x₀, y₀) ∈ Finset.univ.filter fun z : t × t ↦ z.1 ∈ A ∧ z.2 ∉ B
    refine Finset.mem_filter.mpr ?_
    exact ⟨Finset.mem_univ _, ⟨hx₀A, hy₀B⟩⟩
  let slack : t × t → ℝ := fun z ↦ dist z.1 z.2 - (u z.1 + v z.2)
  have hslack_pos : ∀ z ∈ crossPairs, 0 < slack z := by
    intro z hz
    have hz' : z ∈ Finset.univ.filter fun w : t × t ↦ w.1 ∈ A ∧ w.2 ∉ B := by
      simpa [crossPairs] using hz
    have hzA : z.1 ∈ A := (Finset.mem_filter.mp hz').2.1
    have hzB : z.2 ∉ B := (Finset.mem_filter.mp hz').2.2
    -- Proof comment: every cross edge in the cut has positive slack by assumption, so the slack
    -- function is strictly positive on the finite cross set.
    dsimp [slack]
    linarith [hcrossSlack z.1 hzA z.2 hzB]
  let crossSlack : Finset ℝ := crossPairs.image slack
  have hcrossSlack_nonempty : crossSlack.Nonempty := by
    rcases hcrossPairs_nonempty with ⟨z, hz⟩
    exact ⟨slack z, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  let ε : ℝ := Finset.min' crossSlack hcrossSlack_nonempty / 2
  have hmin_pos : 0 < Finset.min' crossSlack hcrossSlack_nonempty := by
    have hmin_mem : Finset.min' crossSlack hcrossSlack_nonempty ∈ crossSlack :=
      Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmin_mem with ⟨z, hz, hzEq⟩
    rw [← hzEq]
    exact hslack_pos z hz
  have hε : 0 < ε := by
    -- Proof comment: half of the minimal cross slack is still positive, so it is a legal shift
    -- size for the cut argument.
    dsimp [ε]
    linarith
  have hcross :
      ∀ x ∈ A, ∀ y ∉ B, u x + v y + ε ≤ dist x y := by
    intro x hx y hy
    have hmem : slack (x, y) ∈ crossSlack := by
      refine Finset.mem_image.mpr ?_
      refine ⟨(x, y), ?_, rfl⟩
      simp [crossPairs, hx, hy]
    have hmin_le : Finset.min' crossSlack hcrossSlack_nonempty ≤ slack (x, y) :=
      Finset.min'_le _ _ hmem
    have hε_le : ε ≤ slack (x, y) := by
      have hε_le_min : ε ≤ Finset.min' crossSlack hcrossSlack_nonempty := by
        dsimp [ε]
        linarith
      dsimp [ε]
      linarith
    -- Proof comment: choosing `ε` below the smallest cross slack preserves feasibility after the
    -- cut shift.
    dsimp [slack] at hε_le ⊢
    linarith
  have hshiftFeas :
      ∀ x y,
        shiftedTransportPotentialLeft A u ε x +
            shiftedTransportPotentialRight B v ε y ≤
          dist x y :=
    shiftedTransportPotentialPair_feasible hε.le hfeas hcross
  have hshiftMax :
      ∫ x, shiftedTransportPotentialLeft A u ε x ∂(P : Measure t) +
          ∫ y, shiftedTransportPotentialRight B v ε y ∂(Q : Measure t) ≤
        ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) :=
    hmax _ _ hshiftFeas
  have hmassDiff_pos :
      0 < ((P : Measure t).real A) - ((Q : Measure t).real B) := sub_pos.mpr hmassGap
  have hshiftImprove :
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) <
        ∫ x, shiftedTransportPotentialLeft A u ε x ∂(P : Measure t) +
          ∫ y, shiftedTransportPotentialRight B v ε y ∂(Q : Measure t) := by
    have hmul_pos : 0 < ε * (((P : Measure t).real A) - ((Q : Measure t).real B)) :=
      mul_pos hε hmassDiff_pos
    -- Proof comment: the shifted objective changes by `ε * (P(A) - Q(B))`, which is strictly
    -- positive under the cut mass-gap hypothesis.
    rw [shiftedTransportPotentialPair_objective_eq
      (htfin := htfin) (P := P) (Q := Q) (u := u) (v := v) (A := A) (B := B) (ε := ε)]
    linarith
  exact (not_lt_of_ge hshiftMax) hshiftImprove

/-- A maximizing feasible finite transport-potential pair already
realizes the supremum of the anchored finite dual set. -/
private theorem maximizingPair_objective_eq_sSupAnchoredDual
    {t : Set E} (htfin : t.Finite) (a₀ : t) (P Q : ProbabilityMeasure t) {u v : t → ℝ}
    (hfeas : ∀ x y, u x + v y ≤ dist x y)
    (hmax :
      ∀ u' v' : t → ℝ, (∀ x y, u' x + v' y ≤ dist x y) →
        ∫ x, u' x ∂(P : Measure t) + ∫ y, v' y ∂(Q : Measure t) ≤
          ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t)) :
    ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) =
      sSup {r : ℝ | ∃ g : t → ℝ,
        g a₀ = 0 ∧
          LipschitzWith 1 g ∧
          r = ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t)} := by
  let dualSet : Set ℝ :=
    {r : ℝ | ∃ g : t → ℝ,
      g a₀ = 0 ∧
        LipschitzWith 1 g ∧
        r = ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t)}
  have hdual_nonempty : dualSet.Nonempty := by
    exact ⟨0, zeroAnchoredPotential_mem_finiteDualSet a₀ P Q⟩
  have hdual_bdd : BddAbove dualSet := by
    refine ⟨(wassersteinDistance P Q).toReal, ?_⟩
    intro r hr
    rcases hr with ⟨g, hg₀, hgLip, rfl⟩
    -- Proof comment: every anchored feasible witness is bounded above by the finite
    -- Wasserstein value through weak duality.
    exact anchoredPotential_objective_le_wassersteinDistance
      (htfin := htfin) (a₀ := a₀) (P := P) (Q := Q) hg₀ hgLip
  obtain ⟨g, hg₀, hgLip, hobjEq, hgmax⟩ :=
    maximizingTransportPotentialPair_inducesAnchoredPotential
      (htfin := htfin) (a₀ := a₀) (P := P) (Q := Q) hfeas hmax
  have hgmem :
      ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t) ∈ dualSet := by
    exact ⟨g, hg₀, hgLip, rfl⟩
  have hsSup_le :
      sSup dualSet ≤
        ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t) := by
    refine csSup_le hdual_nonempty ?_
    intro r hr
    rcases hr with ⟨h, hh₀, hhLip, rfl⟩
    -- Proof comment: the anchored witness induced from pair maximality dominates every other
    -- anchored feasible witness, so it is an upper bound for the whole dual set.
    rw [← hobjEq]
    exact hgmax h hh₀ hhLip
  have hg_le :
      ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t) ≤ sSup dualSet := by
    -- Proof comment: the induced anchored witness belongs to the dual set, so its value is
    -- below the supremum of that set.
    exact le_csSup hdual_bdd hgmem
  -- Proof comment: pair maximality and anchored maximality have the same objective value, and
  -- the anchored maximizer is exactly a `sSup` witness for the finite dual set.
  rw [hobjEq]
  exact le_antisymm hg_le hsSup_le

/-- Once the reduced-cost/support graph is fixed, a reachable left
vertex cannot have a tight edge into an unreachable right vertex. -/
private theorem tightSupportReachabilityCrossSlack
    {t : Set E} {x₀ : t} {g₀ : t → ℝ}
    {step : Sum t t → Sum t t → Prop} {A B : Set t}
    (hg₀feas : ∀ x y, g₀ x + (-g₀ y) ≤ dist x y)
    (hstep_tight : ∀ x y, step (Sum.inl x) (Sum.inr y) ↔ g₀ x - g₀ y = dist x y)
    (hA : ∀ x, x ∈ A ↔ Relation.ReflTransGen step (Sum.inl x₀) (Sum.inl x))
    (hB : ∀ y, y ∈ B ↔ Relation.ReflTransGen step (Sum.inl x₀) (Sum.inr y)) :
    ∀ x ∈ A, ∀ y ∉ B, g₀ x + (-g₀ y) < dist x y := by
  intro x hxA y hyB
  have hxReach : Relation.ReflTransGen step (Sum.inl x₀) (Sum.inl x) := (hA x).1 hxA
  have hfeasXY : g₀ x + (-g₀ y) ≤ dist x y := hg₀feas x y
  -- Proof comment: a non-strict cross edge would be tight, and that tight edge would extend the
  -- left reachability witness to a right reachability witness for `y`.
  by_contra hnot_lt
  have hEq : g₀ x - g₀ y = dist x y := by
    linarith
  have hstep : step (Sum.inl x) (Sum.inr y) := (hstep_tight x y).2 hEq
  have hyReach : Relation.ReflTransGen step (Sum.inl x₀) (Sum.inr y) := by
    exact Relation.ReflTransGen.trans hxReach (Relation.ReflTransGen.single hstep)
  exact hyB ((hB y).2 hyReach)

/-- The support edges of the reduced-cost graph cannot send mass from an
unreachable left vertex into the reachable right set. -/
private theorem tightSupportReachabilityRectangleZero
    {t : Set E} [Fintype t] {x₀ : t} (πμ : Measure (t × t)) [IsFiniteMeasure πμ]
    {step : Sum t t → Sum t t → Prop} {A B : Set t}
    (hA : ∀ x, x ∈ A ↔ Relation.ReflTransGen step (Sum.inl x₀) (Sum.inl x))
    (hB : ∀ y, y ∈ B ↔ Relation.ReflTransGen step (Sum.inl x₀) (Sum.inr y))
    (hstep_support : ∀ x y, step (Sum.inr y) (Sum.inl x) ↔ πμ {(x, y)} ≠ 0) :
    πμ.real (Aᶜ ×ˢ B : Set (t × t)) = 0 := by
  classical
  let AcBFin : Finset (t × t) := Finset.univ.filter fun z ↦ z.1 ∉ A ∧ z.2 ∈ B
  have hAcBFin_eq : ((AcBFin : Finset (t × t)) : Set (t × t)) = Aᶜ ×ˢ B := by
    ext z
    simp [AcBFin]
  rw [← hAcBFin_eq, ← MeasureTheory.sum_measureReal_singleton (μ := πμ) (s := AcBFin)]
  refine Finset.sum_eq_zero ?_
  intro z hz
  have hzA : z.1 ∉ A := (Finset.mem_filter.mp hz).2.1
  have hzB : z.2 ∈ B := (Finset.mem_filter.mp hz).2.2
  have hzZero : πμ {z} = 0 := by
    -- Proof comment: a positive-mass atom in `Aᶜ × B` would add a support edge from a reachable
    -- right vertex to an unreachable left vertex, contradicting closure of reachability.
    by_contra hzMass
    have hyReach : Relation.ReflTransGen step (Sum.inl x₀) (Sum.inr z.2) := (hB z.2).1 hzB
    have hstep : step (Sum.inr z.2) (Sum.inl z.1) := (hstep_support z.1 z.2).2 hzMass
    have hxReach : Relation.ReflTransGen step (Sum.inl x₀) (Sum.inl z.1) := by
      exact Relation.ReflTransGen.trans hyReach (Relation.ReflTransGen.single hstep)
    exact hzA ((hA z.1).2 hxReach)
  simp [Measure.real_def, hzZero]

/-- A right-reaching witness in the bipartite reduced-cost graph ends
with a tight edge from some reachable left predecessor. -/
private theorem reachableRight_hasLastTightEdge
    {t : Set E} {x₀ y₀ : t} {g₀ : t → ℝ} {step : Sum t t → Sum t t → Prop}
    (hstep_right_right : ∀ y y' : t, ¬ step (Sum.inr y) (Sum.inr y'))
    (hstep_tight : ∀ x y, step (Sum.inl x) (Sum.inr y) ↔ g₀ x - g₀ y = dist x y)
    (hreach : Relation.ReflTransGen step (Sum.inl x₀) (Sum.inr y₀)) :
    ∃ x, Relation.ReflTransGen step (Sum.inl x₀) (Sum.inl x) ∧
      g₀ x - g₀ y₀ = dist x y₀ := by
  -- Proof comment: the last edge of any right-reaching witness must come from the left part of
  -- the bipartite graph, and `hstep_tight` then identifies that final edge as tight.
  rcases Relation.ReflTransGen.cases_tail hreach with hEq | ⟨c, hcReach, hcy⟩
  · cases hEq
  · cases c with
    | inl x =>
        exact ⟨x, hcReach, (hstep_tight x y₀).1 hcy⟩
    | inr y =>
        exact False.elim (hstep_right_right y y₀ hcy)

/-- A nontrivial left-reaching witness in the bipartite reduced-cost
graph ends with a positive-mass support edge from some reachable right predecessor. -/
private theorem reachableLeft_hasLastSupportEdge
    {t : Set E} {x₀ x₁ : t} {step : Sum t t → Sum t t → Prop} {πμ : Measure (t × t)}
    (hstep_left_left : ∀ x x' : t, ¬ step (Sum.inl x) (Sum.inl x'))
    (hstep_support : ∀ x y, step (Sum.inr y) (Sum.inl x) ↔ πμ {(x, y)} ≠ 0)
    (hreach : Relation.ReflTransGen step (Sum.inl x₀) (Sum.inl x₁))
    (hx₁ : x₁ ≠ x₀) :
    ∃ y, Relation.ReflTransGen step (Sum.inl x₀) (Sum.inr y) ∧
      πμ {(x₁, y)} ≠ 0 := by
  -- Proof comment: because the theorem-local graph has no left-to-left edges, the last step of a
  -- nontrivial left-reaching witness must come from a right vertex, and `hstep_support`
  -- identifies that final step with a positive-mass support atom.
  rcases Relation.ReflTransGen.cases_tail hreach with hEq | ⟨c, hcReach, hcx⟩
  · exact False.elim <| hx₁ <| by
      cases hEq
      rfl
  · cases c with
    | inl x =>
        exact False.elim (hstep_left_left x x₁ hcx)
    | inr y =>
        exact ⟨y, hcReach, (hstep_support x₁ y).1 hcx⟩

/-- Ordered alternating data for a left-to-right reachability witness
in the reduced-cost/support graph. The `extend` constructor records one tight forward edge
followed by one positive-mass backward support edge, so iterating it packages the alternating
pattern `x₀ → y₁ ← x₁ → ... → y₀`. -/
private inductive ReachableRightData {t : Set E} (g₀ : t → ℝ)
    (πμ : Measure (t × t)) : t → t → Type _
  | direct {x y : t} (htight : g₀ x - g₀ y = dist x y) :
      ReachableRightData g₀ πμ x y
  | extend {x y₁ x₁ y₀ : t}
      (htight : g₀ x - g₀ y₁ = dist x y₁)
      (hsupport : πμ {(x₁, y₁)} ≠ 0)
      (tail : ReachableRightData g₀ πμ x₁ y₀) :
      ReachableRightData g₀ πμ x y₀

/-- Parse an explicit chain witness from a left vertex to a right
vertex into ordered alternating reachability data. -/
private def reachableRightData_of_isChain
    {t : Set E} {πμ : Measure (t × t)} {g₀ : t → ℝ}
    {step : Sum t t → Sum t t → Prop}
    (hstep_left_left : ∀ x x' : t, ¬ step (Sum.inl x) (Sum.inl x'))
    (hstep_right_right : ∀ y y' : t, ¬ step (Sum.inr y) (Sum.inr y'))
    (hstep_tight : ∀ x y, step (Sum.inl x) (Sum.inr y) ↔ g₀ x - g₀ y = dist x y)
    (hstep_support : ∀ x y, step (Sum.inr y) (Sum.inl x) ↔ πμ {(x, y)} ≠ 0)
    {x₀ y₀ : t} {l : List (Sum t t)}
    (hl : List.IsChain step l)
    (hhead : l.head? = some (Sum.inl x₀))
    (hlast : l.getLast? = some (Sum.inr y₀)) :
    ReachableRightData g₀ πμ x₀ y₀ := by
  match l with
  | [] =>
      cases hhead
  | [a] =>
      have ha : a = Sum.inl x₀ := by
        simpa using hhead
      subst a
      cases hlast
  | a :: Sum.inl x :: l' =>
      have ha : a = Sum.inl x₀ := by
        simpa using hhead
      subst a
      have hab : step (Sum.inl x₀) (Sum.inl x) := by
        exact (List.isChain_cons.1 hl).1 _ (by simp)
      exact False.elim (hstep_left_left x₀ x hab)
  | a :: Sum.inr y₁ :: [] =>
      have ha : a = Sum.inl x₀ := by
        simpa using hhead
      subst a
      have hab : step (Sum.inl x₀) (Sum.inr y₁) := by
        exact (List.isChain_cons.1 hl).1 _ (by simp)
      have htight : g₀ x₀ - g₀ y₁ = dist x₀ y₁ := (hstep_tight x₀ y₁).1 hab
      have hy : y₁ = y₀ := by
        simpa using hlast
      subst hy
      -- Proof comment: a two-vertex chain is exactly one tight edge, so it is already the base
      -- alternating witness.
      exact ReachableRightData.direct htight
  | a :: Sum.inr y₁ :: Sum.inr y :: l' =>
      have ha : a = Sum.inl x₀ := by
        simpa using hhead
      subst a
      have htail : List.IsChain step (Sum.inr y₁ :: Sum.inr y :: l') := (List.isChain_cons.1 hl).2
      have hy : step (Sum.inr y₁) (Sum.inr y) := by
        exact (List.isChain_cons.1 htail).1 _ (by simp)
      exact False.elim (hstep_right_right y₁ y hy)
  | a :: Sum.inr y₁ :: Sum.inl x₁ :: l' =>
      have ha : a = Sum.inl x₀ := by
        simpa using hhead
      subst a
      have hab : step (Sum.inl x₀) (Sum.inr y₁) := by
        exact (List.isChain_cons.1 hl).1 _ (by simp)
      have htight : g₀ x₀ - g₀ y₁ = dist x₀ y₁ := (hstep_tight x₀ y₁).1 hab
      have htail : List.IsChain step (Sum.inr y₁ :: Sum.inl x₁ :: l') := (List.isChain_cons.1 hl).2
      have hsupportStep : step (Sum.inr y₁) (Sum.inl x₁) := by
        exact (List.isChain_cons.1 htail).1 _ (by simp)
      have htail₂ : List.IsChain step (Sum.inl x₁ :: l') := (List.isChain_cons.1 htail).2
      have hsupport : πμ {(x₁, y₁)} ≠ 0 := (hstep_support x₁ y₁).1 hsupportStep
      -- Proof comment: after peeling one tight/support pair, the remaining subchain starts again
      -- at a left vertex and ends at the same right target.
      exact ReachableRightData.extend htight hsupport
        (reachableRightData_of_isChain hstep_left_left hstep_right_right
          hstep_tight hstep_support htail₂ (by simp) (by simpa using hlast))
termination_by l.length
decreasing_by simp_wf

/-- Convert a reachability witness in the reduced-cost/support graph
into ordered alternating data. -/
private def reachableRightData_of_reflTransGen
    {t : Set E} {πμ : Measure (t × t)} {g₀ : t → ℝ}
    {step : Sum t t → Sum t t → Prop}
    (hstep_left_left : ∀ x x' : t, ¬ step (Sum.inl x) (Sum.inl x'))
    (hstep_right_right : ∀ y y' : t, ¬ step (Sum.inr y) (Sum.inr y'))
    (hstep_tight : ∀ x y, step (Sum.inl x) (Sum.inr y) ↔ g₀ x - g₀ y = dist x y)
    (hstep_support : ∀ x y, step (Sum.inr y) (Sum.inl x) ↔ πμ {(x, y)} ≠ 0)
    {x₀ y₀ : t}
    (hreach : Relation.ReflTransGen step (Sum.inl x₀) (Sum.inr y₀)) :
    ReachableRightData g₀ πμ x₀ y₀ := by
  classical
  let l : List (Sum t t) := Classical.choose (List.exists_isChain_cons_of_relationReflTransGen hreach)
  have hl_and_last :
      List.IsChain step (Sum.inl x₀ :: l) ∧
        (Sum.inl x₀ :: l).getLast (List.cons_ne_nil _ _) = Sum.inr y₀ :=
    Classical.choose_spec (List.exists_isChain_cons_of_relationReflTransGen hreach)
  have hlast :
      (Sum.inl x₀ :: l).getLast? = some (Sum.inr y₀) := by
    rw [List.getLast?_eq_getLast_of_ne_nil (l := Sum.inl x₀ :: l) (List.cons_ne_nil _ _)]
    simpa using congrArg some hl_and_last.2
  -- Proof comment: the chain API exposes the reachability witness as an explicit finite list, and
  -- the theorem-local parser then strips off one tight/support pair at a time.
  exact reachableRightData_of_isChain hstep_left_left hstep_right_right hstep_tight
    hstep_support hl_and_last.1 (by simp) hlast

/-- List the tight forward edges carried by ordered alternating data. -/
private def ReachableRightData.tightPairs
    {t : Set E} {g₀ : t → ℝ} {πμ : Measure (t × t)} {x y : t} :
    ReachableRightData g₀ πμ x y → List (t × t)
  | .direct (x := x) (y := y) _ => [(x, y)]
  | .extend (x := x) (y₁ := y₁) _ _ tail => (x, y₁) :: tail.tightPairs

/-- List the positive-mass backward support edges carried by ordered
alternating data. -/
private def ReachableRightData.supportPairs
    {t : Set E} {g₀ : t → ℝ} {πμ : Measure (t × t)} {x y : t} :
    ReachableRightData g₀ πμ x y → List (t × t)
  | .direct _ => []
  | .extend (x₁ := x₁) (y₁ := y₁) _ _ tail => (x₁, y₁) :: tail.supportPairs

/-- Every ordered alternating witness has exactly one more tight edge
than support edge, matching the open path from the anchor to the terminal right vertex. -/
private theorem ReachableRightData.tightPairs_length_eq_supportPairs_length_succ
    {t : Set E} {g₀ : t → ℝ} {πμ : Measure (t × t)} {x y : t}
    (data : ReachableRightData g₀ πμ x y) :
    data.tightPairs.length = data.supportPairs.length + 1 := by
  induction data with
  | direct =>
      simp [ReachableRightData.tightPairs, ReachableRightData.supportPairs]
  | extend _ _ tail ih =>
      simp [ReachableRightData.tightPairs, ReachableRightData.supportPairs, ih]

/-- Every recorded backward support edge in ordered alternating data
comes from a positive-mass singleton of `πμ`. -/
private theorem ReachableRightData.supportPairs_mass_ne_zero
    {t : Set E} {g₀ : t → ℝ} {πμ : Measure (t × t)} {x y : t}
    (data : ReachableRightData g₀ πμ x y) :
    ∀ p ∈ data.supportPairs, πμ {p} ≠ 0 := by
  intro p hp
  induction data with
  | direct =>
      -- Proof comment: the base alternating witness has no backward support edges.
      simpa [ReachableRightData.supportPairs] using hp
  | extend htight hsupport tail ih =>
      -- Proof comment: the head support edge is positive by construction, and every tail support
      -- edge keeps the same positivity certificate by induction.
      simp [ReachableRightData.supportPairs] at hp
      rcases hp with rfl | hp
      · simpa using hsupport
      · exact ih hp

/-- Count how often a left endpoint appears in a list of pairs. -/
private def leftEndpointCount {α : Type*} [DecidableEq α] (x : α) (pairs : List (α × α)) : Nat :=
  (pairs.map Prod.fst).count x

/-- Count how often a right endpoint appears in a list of pairs. -/
private def rightEndpointCount {α : Type*} [DecidableEq α] (y : α) (pairs : List (α × α)) : Nat :=
  (pairs.map Prod.snd).count y

/-- The tight/add list and the removable list carry the same left-endpoint
multiplicities once the slack atom is appended at the end. -/
private theorem ReachableRightData.leftEndpointCount_balance
    {t : Set E} [DecidableEq t] {g₀ : t → ℝ} {πμ : Measure (t × t)} {x y : t}
    (data : ReachableRightData g₀ πμ x y) :
    ∀ a, leftEndpointCount a data.tightPairs =
      leftEndpointCount a (data.supportPairs ++ [(x, y)]) := by
  intro a
  induction data generalizing a with
  | direct =>
      -- Proof comment: in the base case both sides count the single endpoint of the lone tight
      -- edge `(x, y)`.
      simp [ReachableRightData.tightPairs, ReachableRightData.supportPairs,
        leftEndpointCount]
  | extend htight hsupport tail ih =>
      rename_i x y₁ x₁ y₀
      -- Proof comment: the new front tight edge contributes one `x`, while the appended closing
      -- slack atom contributes the same `x` on the removable side; the tail induction accounts
      -- for the remaining interior multiplicities.
      calc
        leftEndpointCount a ((ReachableRightData.extend htight hsupport tail).tightPairs) =
            List.count a [x] + leftEndpointCount a tail.tightPairs := by
          by_cases hax : a = x
          · subst hax
            simp [ReachableRightData.tightPairs, leftEndpointCount, Nat.add_comm]
          · have hxa : ¬ x = a := by
              intro hxa
              exact hax hxa.symm
            simpa [ReachableRightData.tightPairs, leftEndpointCount, List.count_cons, hxa,
              Nat.add_comm]
        _ = List.count a [x] + leftEndpointCount a (tail.supportPairs ++ [(x₁, y₀)]) := by
          rw [ih a]
        _ = List.count a [x₁] + (List.count a [x] + leftEndpointCount a tail.supportPairs) := by
          simp [leftEndpointCount, List.map_append, Nat.add_assoc, Nat.add_left_comm,
            Nat.add_comm]
        _ = leftEndpointCount a (((ReachableRightData.extend htight hsupport tail).supportPairs) ++
            [(x, y₀)]) := by
          simp [ReachableRightData.supportPairs, leftEndpointCount, List.map_append,
            List.count_cons, List.count_append, Nat.add_assoc, Nat.add_left_comm,
            Nat.add_comm]

/-- The tight/add list and the removable list carry the same right-endpoint
multiplicities once the slack atom is appended at the end. -/
private theorem ReachableRightData.rightEndpointCount_balance
    {t : Set E} [DecidableEq t] {g₀ : t → ℝ} {πμ : Measure (t × t)} {x y : t}
    (data : ReachableRightData g₀ πμ x y) :
    ∀ b, rightEndpointCount b data.tightPairs =
      rightEndpointCount b (data.supportPairs ++ [(x, y)]) := by
  intro b
  induction data generalizing b with
  | direct =>
      -- Proof comment: the base case records the same terminal right endpoint on both sides.
      simp [ReachableRightData.tightPairs, ReachableRightData.supportPairs,
        rightEndpointCount]
  | extend htight hsupport tail ih =>
      rename_i x y₁ x₁ y₀
      -- Proof comment: the head tight edge and the head removable support edge share the same
      -- right endpoint `y₁`, while the tail induction matches the remaining occurrences and the
      -- final slack atom contributes the terminal right endpoint `y₀`.
      calc
        rightEndpointCount b ((ReachableRightData.extend htight hsupport tail).tightPairs) =
            List.count b [y₁] + rightEndpointCount b tail.tightPairs := by
          by_cases hby₁ : b = y₁
          · subst hby₁
            simp [ReachableRightData.tightPairs, rightEndpointCount, Nat.add_comm]
          · have hy₁b : ¬ y₁ = b := by
              intro hy₁b
              exact hby₁ hy₁b.symm
            simpa [ReachableRightData.tightPairs, rightEndpointCount, List.count_cons, hy₁b,
              Nat.add_comm]
        _ = List.count b [y₁] + rightEndpointCount b (tail.supportPairs ++ [(x₁, y₀)]) := by
          rw [ih b]
        _ = List.count b [y₁] + (List.count b [y₀] + rightEndpointCount b tail.supportPairs) := by
          simp [rightEndpointCount, List.map_append, Nat.add_assoc, Nat.add_left_comm,
            Nat.add_comm]
        _ = rightEndpointCount b (((ReachableRightData.extend htight hsupport tail).supportPairs) ++
            [(x, y₀)]) := by
          simp [ReachableRightData.supportPairs, rightEndpointCount, List.map_append,
            List.count_cons, List.count_append, Nat.add_assoc, Nat.add_left_comm,
            Nat.add_comm]

/-- Ordered alternating data preserves both left-endpoint and
right-endpoint multiplicities between added tight edges and removable support edges plus the final
slack atom. -/
private theorem ReachableRightData.endpointCountBalance
    {t : Set E} [DecidableEq t] {g₀ : t → ℝ} {πμ : Measure (t × t)} {x y : t}
    (data : ReachableRightData g₀ πμ x y) :
    (∀ a, leftEndpointCount a data.tightPairs =
        leftEndpointCount a (data.supportPairs ++ [(x, y)])) ∧
      (∀ b, rightEndpointCount b data.tightPairs =
        rightEndpointCount b (data.supportPairs ++ [(x, y)])) := by
  -- Proof comment: the left and right endpoint counts are independent bookkeeping invariants, so
  -- we package the two previously separated count lemmas into one reusable statement.
  exact ⟨data.leftEndpointCount_balance, data.rightEndpointCount_balance⟩

/-- The transport cost attached to a pair is just its metric distance. -/
private def pairTransportCost {α : Type*} [MetricSpace α] (p : α × α) : ℝ :=
  dist p.1 p.2

/-- The total cost along the tight edges is bounded by the total cost
along the backward support edges plus the endpoint potential gap. -/
private theorem ReachableRightData.tightCost_le_supportCost_add_gap
    {t : Set E} {g₀ : t → ℝ} {πμ : Measure (t × t)} {x y : t}
    (data : ReachableRightData g₀ πμ x y)
    (hg₀feas : ∀ x y, g₀ x + (-g₀ y) ≤ dist x y) :
    (data.tightPairs.map pairTransportCost).sum ≤
      (data.supportPairs.map pairTransportCost).sum + (g₀ x - g₀ y) := by
  induction data with
  | direct htight =>
      -- Proof comment: the base path has one tight edge and no backward support edges, so the
      -- claimed estimate is exactly the tight-edge equality.
      simp [ReachableRightData.tightPairs, ReachableRightData.supportPairs,
        pairTransportCost, htight]
  | extend htight hsupport tail ih =>
      rename_i x y₁ x₁ y₀
      have hsupportFeas : g₀ x₁ - g₀ y₁ ≤ dist x₁ y₁ := by
        -- Proof comment: feasibility bounds the removable support edge by the potential gap
        -- across that edge.
        simpa [sub_eq_add_neg] using hg₀feas x₁ y₁
      -- Proof comment: the tight equalities telescope along the path, and the support-edge
      -- feasibility estimate absorbs the remaining interior gap.
      calc
        ((ReachableRightData.extend htight hsupport tail).tightPairs.map pairTransportCost).sum =
            dist x y₁ + (tail.tightPairs.map pairTransportCost).sum := by
          simp [ReachableRightData.tightPairs, pairTransportCost]
        _ = (g₀ x - g₀ y₁) + (tail.tightPairs.map pairTransportCost).sum := by
          rw [htight]
        _ ≤ (g₀ x - g₀ y₁) +
              ((tail.supportPairs.map pairTransportCost).sum + (g₀ x₁ - g₀ y₀)) := by
          gcongr
        _ = (tail.supportPairs.map pairTransportCost).sum +
              ((g₀ x₁ - g₀ y₁) + (g₀ x - g₀ y₀)) := by
          ring
        _ ≤ (tail.supportPairs.map pairTransportCost).sum +
              (dist x₁ y₁ + (g₀ x - g₀ y₀)) := by
          gcongr
        _ = ((ReachableRightData.extend htight hsupport tail).supportPairs.map pairTransportCost).sum +
              (g₀ x - g₀ y₀) := by
          simp [ReachableRightData.supportPairs, pairTransportCost, add_assoc, add_left_comm,
            add_comm]

/-- Once the closing slack atom is appended to the removable support
list, the removable total transport cost strictly exceeds the added tight cost. -/
private theorem ReachableRightData.strictCostDrop
    {t : Set E} {g₀ : t → ℝ} {πμ : Measure (t × t)} {x y : t}
    (data : ReachableRightData g₀ πμ x y)
    (hg₀feas : ∀ x y, g₀ x + (-g₀ y) ≤ dist x y)
    (hslack : g₀ x - g₀ y < dist x y) :
    (data.tightPairs.map pairTransportCost).sum <
      ((data.supportPairs ++ [(x, y)]).map pairTransportCost).sum := by
  have hle := data.tightCost_le_supportCost_add_gap hg₀feas
  -- Proof comment: the path telescoping bound reduces the whole inequality to the strict slack on
  -- the closing atom `(x, y)`.
  calc
    (data.tightPairs.map pairTransportCost).sum ≤
        (data.supportPairs.map pairTransportCost).sum + (g₀ x - g₀ y) := hle
    _ < (data.supportPairs.map pairTransportCost).sum + dist x y := by
      gcongr
    _ = ((data.supportPairs ++ [(x, y)]).map pairTransportCost).sum := by
      simp [pairTransportCost, List.map_append, add_assoc, add_left_comm, add_comm]

/-- Summing pair multiplicities over the second coordinate recovers the
multiplicity of the left endpoint. -/
private theorem sum_pairCount_eq_leftEndpointCount
    {α : Type*} [Fintype α] [DecidableEq α] (a : α) (pairs : List (α × α)) :
    ∑ b : α, pairs.count (a, b) = leftEndpointCount a pairs := by
  induction pairs with
  | nil =>
      -- Proof comment: the empty list contributes no pairs and no left endpoints.
      simp [leftEndpointCount]
  | cons p pairs ih =>
      rcases p with ⟨x, y⟩
      by_cases hxa : x = a
      · subst hxa
        -- Proof comment: the new head contributes exactly one extra pair in the `a`-row.
        calc
          ∑ b : α, List.count (x, b) ((x, y) :: pairs) =
              ∑ b : α, ((if b = y then 1 else 0) + List.count (x, b) pairs) := by
            refine Finset.sum_congr rfl ?_
            intro b hb
            by_cases hby : b = y
            · subst hby
              simp [Nat.add_comm]
            · have hneq : (x, b) ≠ (x, y) := by
                intro h
                exact hby (Prod.mk.inj h).2
              have hyb : y ≠ b := by simpa [eq_comm] using hby
              simpa [List.count_cons, hneq, hyb, Nat.add_comm]
          _ = (∑ b : α, if b = y then 1 else 0) + ∑ b : α, List.count (x, b) pairs := by
            rw [Finset.sum_add_distrib]
          _ = 1 + ∑ b : α, List.count (x, b) pairs := by
            simp
          _ = 1 + leftEndpointCount x pairs := by rw [ih]
          _ = leftEndpointCount x ((x, y) :: pairs) := by
            simp [leftEndpointCount, Nat.add_comm]
      · -- Proof comment: if the head starts at a different left endpoint, both row counts are
        -- unchanged and the induction hypothesis carries the whole computation.
        simp [leftEndpointCount, ih, hxa]

/-- Summing pair multiplicities over the first coordinate recovers the
multiplicity of the right endpoint. -/
private theorem sum_pairCount_eq_rightEndpointCount
    {α : Type*} [Fintype α] [DecidableEq α] (b : α) (pairs : List (α × α)) :
    ∑ a : α, pairs.count (a, b) = rightEndpointCount b pairs := by
  induction pairs with
  | nil =>
      -- Proof comment: the empty list contributes no pairs and no right endpoints.
      simp [rightEndpointCount]
  | cons p pairs ih =>
      rcases p with ⟨x, y⟩
      by_cases hyb : y = b
      · subst hyb
        -- Proof comment: the new head contributes exactly one extra pair in the `b`-column.
        calc
          ∑ a : α, List.count (a, y) ((x, y) :: pairs) =
              ∑ a : α, ((if a = x then 1 else 0) + List.count (a, y) pairs) := by
            refine Finset.sum_congr rfl ?_
            intro a ha
            by_cases hax : a = x
            · subst hax
              simp [Nat.add_comm]
            · have hneq : (a, y) ≠ (x, y) := by
                intro h
                exact hax (Prod.mk.inj h).1
              have hxa : x ≠ a := by simpa [eq_comm] using hax
              simpa [List.count_cons, hneq, hxa, Nat.add_comm]
          _ = (∑ a : α, if a = x then 1 else 0) + ∑ a : α, List.count (a, y) pairs := by
            rw [Finset.sum_add_distrib]
          _ = 1 + ∑ a : α, List.count (a, y) pairs := by
            simp
          _ = 1 + rightEndpointCount y pairs := by rw [ih]
          _ = rightEndpointCount y ((x, y) :: pairs) := by
            simp [rightEndpointCount, Nat.add_comm]
      · -- Proof comment: if the head ends at a different right endpoint, both column counts are
        -- unchanged and the induction hypothesis carries the computation.
        simp [rightEndpointCount, ih, hyb]

/-- On a finite type, the weighted sum of multiplicities of a list is
the sum of the weights along that list. -/
private theorem sum_count_mul_eq_listSum
    {α : Type*} [Fintype α] [DecidableEq α] (pairs : List α) (f : α → ℝ) :
    ∑ a : α, (pairs.count a : ℝ) * f a = (pairs.map f).sum := by
  induction pairs with
  | nil =>
      -- Proof comment: the empty list has zero multiplicity at every point, so both sides vanish.
      simp
  | cons a pairs ih =>
      -- Proof comment: the head contributes one extra copy of `f a`, and the induction
      -- hypothesis handles the tail multiplicities.
      simp [List.count_cons, ih, Finset.sum_add_distrib, add_mul, add_assoc, add_left_comm,
        add_comm]

/-- On a finite subtype, summing the multiplicities of all pairs in the
`a`-row recovers the left-endpoint multiplicity of `a`. -/
private theorem subtypePairCount_eq_leftEndpointCount
    {t : Set E} [Fintype t] [DecidableEq t] (a : t) (pairs : List (t × t)) :
    ∑ b : t, List.count (a, b) pairs = leftEndpointCount a pairs := by
  induction pairs with
  | nil =>
      -- Proof comment: the empty list contributes no row mass.
      simp [leftEndpointCount]
  | cons p pairs ih =>
      rcases p with ⟨x, y⟩
      by_cases hxa : x = a
      · subst hxa
        calc
          ∑ b : t, List.count (x, b) ((x, y) :: pairs) =
              ∑ b : t, ((if b = y then 1 else 0) + List.count (x, b) pairs) := by
            refine Finset.sum_congr rfl ?_
            intro b hb
            by_cases hby : b = y
            · subst hby
              simp [Nat.add_comm]
            · have hneq : (x, b) ≠ (x, y) := by
                intro h
                exact hby (Prod.mk.inj h).2
              have hyb : y ≠ b := by simpa [eq_comm] using hby
              simpa [List.count_cons, hneq, hyb, Nat.add_comm]
          _ = (∑ b : t, if b = y then 1 else 0) + ∑ b : t, List.count (x, b) pairs := by
            rw [Finset.sum_add_distrib]
          _ = 1 + ∑ b : t, List.count (x, b) pairs := by
            simp
          _ = 1 + leftEndpointCount x pairs := by rw [ih]
          _ = leftEndpointCount x ((x, y) :: pairs) := by
            simp [leftEndpointCount, Nat.add_comm]
      · simp [leftEndpointCount, ih, hxa]

/-- On a finite subtype, summing the multiplicities of all pairs in the
`b`-column recovers the right-endpoint multiplicity of `b`. -/
private theorem subtypePairCount_eq_rightEndpointCount
    {t : Set E} [Fintype t] [DecidableEq t] (b : t) (pairs : List (t × t)) :
    ∑ a : t, List.count (a, b) pairs = rightEndpointCount b pairs := by
  induction pairs with
  | nil =>
      -- Proof comment: the empty list contributes no column mass.
      simp [rightEndpointCount]
  | cons p pairs ih =>
      rcases p with ⟨x, y⟩
      by_cases hyb : y = b
      · subst hyb
        calc
          ∑ a : t, List.count (a, y) ((x, y) :: pairs) =
              ∑ a : t, ((if a = x then 1 else 0) + List.count (a, y) pairs) := by
            refine Finset.sum_congr rfl ?_
            intro a ha
            by_cases hax : a = x
            · subst hax
              simp [Nat.add_comm]
            · have hneq : (a, y) ≠ (x, y) := by
                intro h
                exact hax (Prod.mk.inj h).1
              have hxa : x ≠ a := by simpa [eq_comm] using hax
              simpa [List.count_cons, hneq, hxa, Nat.add_comm]
          _ = (∑ a : t, if a = x then 1 else 0) + ∑ a : t, List.count (a, y) pairs := by
            rw [Finset.sum_add_distrib]
          _ = 1 + ∑ a : t, List.count (a, y) pairs := by
            simp
          _ = 1 + rightEndpointCount y pairs := by rw [ih]
          _ = rightEndpointCount y ((x, y) :: pairs) := by
            simp [rightEndpointCount, Nat.add_comm]
      · simp [rightEndpointCount, ih, hyb]

/-- On a finite subtype, the weighted sum of multiplicities of a list
of pairs equals the list-sum of the weights. -/
private theorem subtypeSum_count_mul_eq_listSum
    {t : Set E} [Fintype t] [DecidableEq t] (pairs : List (t × t)) (f : t × t → ℝ) :
    ∑ p : t × t, (pairs.count p : ℝ) * f p = (pairs.map f).sum := by
  induction pairs with
  | nil =>
      -- Proof comment: the empty list contributes zero weight.
      simp
  | cons p pairs ih =>
      -- Proof comment: the head contributes one extra copy of `f p`, and the tail follows by
      -- induction.
      simp [List.count_cons, ih, Finset.sum_add_distrib, add_mul, add_assoc, add_left_comm,
        add_comm]

/-- A finite family of positive singleton masses admits a uniform
positive perturbation scale that fits beneath every multiplicity-weighted singleton mass. -/
private theorem existsPositiveAtomicScale
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α] [DecidableEq α]
    (μ : Measure α) (removable : List α)
    (hpos : ∀ p ∈ removable, 0 < μ.real {p}) :
    ∃ ε > 0, ∀ p : α, (removable.count p : ℝ) * ε ≤ μ.real {p} := by
  classical
  by_cases hrem : removable = []
  · refine ⟨1, zero_lt_one, ?_⟩
    intro p
    -- Proof comment: if there is nothing to remove, every multiplicity is zero and any positive
    -- scale works.
    simp [hrem]
  · let active : Finset α := Finset.univ.filter fun p ↦ 0 < removable.count p
    have hactive_nonempty : active.Nonempty := by
      obtain ⟨p, hp⟩ : ∃ p, p ∈ removable := by
        cases removable with
        | nil =>
            cases hrem rfl
        | cons p ps =>
            exact ⟨p, by simp⟩
      have hcount_pos : 0 < removable.count p := List.count_pos_iff.2 hp
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hcount_pos⟩⟩
    let capacity : α → ℝ := fun p ↦ μ.real {p} / (removable.count p : ℝ)
    let capacities : Finset ℝ := active.image capacity
    have hcapacities_nonempty : capacities.Nonempty := by
      rcases hactive_nonempty with ⟨p, hp⟩
      exact ⟨capacity p, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    have hcapacity_pos : ∀ p, p ∈ active → 0 < capacity p := by
      intro p hp
      have hcount_pos : 0 < removable.count p := (Finset.mem_filter.mp hp).2
      have hp_mem : p ∈ removable := List.count_pos_iff.1 hcount_pos
      have hμ_pos : 0 < μ.real {p} := hpos p hp_mem
      dsimp [capacity]
      exact div_pos hμ_pos (by exact_mod_cast hcount_pos)
    have hmin_pos : 0 < Finset.min' capacities hcapacities_nonempty := by
      have hmin_mem : Finset.min' capacities hcapacities_nonempty ∈ capacities :=
        Finset.min'_mem _ _
      rcases Finset.mem_image.mp hmin_mem with ⟨p, hp, hpEq⟩
      rw [← hpEq]
      exact hcapacity_pos p hp
    refine ⟨Finset.min' capacities hcapacities_nonempty / 2, by linarith, ?_⟩
    intro p
    by_cases hp : 0 < removable.count p
    · have hp_active : p ∈ active := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
      have hp_mem_capacity : capacity p ∈ capacities := by
        exact Finset.mem_image.mpr ⟨p, hp_active, rfl⟩
      have hε_le_min : Finset.min' capacities hcapacities_nonempty / 2 ≤
          Finset.min' capacities hcapacities_nonempty := by
        linarith
      have hmin_le : Finset.min' capacities hcapacities_nonempty ≤ capacity p :=
        Finset.min'_le _ _ hp_mem_capacity
      have hε_le_capacity : Finset.min' capacities hcapacities_nonempty / 2 ≤ capacity p :=
        le_trans hε_le_min hmin_le
      have hmul :=
        mul_le_mul_of_nonneg_left hε_le_capacity (by positivity : 0 ≤ (removable.count p : ℝ))
      have hcount_ne : (removable.count p : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt hp)
      calc
        (removable.count p : ℝ) * (Finset.min' capacities hcapacities_nonempty / 2) ≤
            (removable.count p : ℝ) * capacity p := hmul
        _ = μ.real {p} := by
          dsimp [capacity]
          rw [mul_div_cancel₀ _ hcount_ne]
    · have hcount_zero : removable.count p = 0 := by
        exact le_antisymm (Nat.le_of_not_gt hp) (Nat.zero_le _)
      -- Proof comment: outside the removable list, the multiplicity bound is vacuous.
      simp [hcount_zero]

/-- An alternating tight/support path from the left to the right endpoint of a positive-mass slack
atom permits a feasible mass perturbation of strictly smaller cost. -/
private theorem reachableRightDataAtomicPerturbationContradictsOptimality
    {t : Set E} [Fintype t] (P Q : ProbabilityMeasure t)
    (πopt : Coupling P Q) (πμ : Measure (t × t)) {x y : t}
    {g₀ : t → ℝ} (data : ReachableRightData g₀ πμ x y)
    (hπμ : πμ = ((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)))
    (hπoptCost :
      ∫ z : t × t, dist z.1 z.2 ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) =
        (wassersteinDistance P Q).toReal)
    (hg₀feas : ∀ x y, g₀ x + (-g₀ y) ≤ dist x y)
    (hxy_mass : ((πopt.1 : Measure (t × t)) {(x, y)}) ≠ 0)
    (hslackG₀ : g₀ x - g₀ y < dist x y) :
    False := by
  classical
  -- Local instance justification (defeq pin): the atomic scale bound counts pairs using the BEq derived from DecidableEq.
  letI : BEq (t × t) := instBEqOfDecidableEq
  subst πμ
  let removable : List (t × t) := data.supportPairs ++ [(x, y)]
  let added : List (t × t) := data.tightPairs
  have hsupportMass :
      ∀ p ∈ data.supportPairs, ((πopt.1 : Measure (t × t)) {p}) ≠ 0 :=
    data.supportPairs_mass_ne_zero
  have hendpointBalance := data.endpointCountBalance
  have hcostDrop := data.strictCostDrop hg₀feas hslackG₀
  have hremovableMassPos :
      ∀ p ∈ removable, 0 < ((πopt.1 : Measure (t × t)).real {p}) := by
    intro p hp
    simp [removable] at hp
    rcases hp with hp | hp
    · exact ENNReal.toReal_pos (hsupportMass p hp) (measure_ne_top _ _)
    · subst hp
      exact ENNReal.toReal_pos hxy_mass (measure_ne_top _ _)
  obtain ⟨ε, hεpos, hεbound⟩ :=
    existsPositiveAtomicScale ((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t))
      removable hremovableMassPos
  let weight : t × t → ℝ := fun p ↦
    (πopt.1 ({p} : Set (t × t)) : ℝ) +
      (added.count p : ℝ) * ε - (removable.count p : ℝ) * ε
  have hweight_nonneg : ∀ p, 0 ≤ weight p := by
    intro p
    have hremove_le : (removable.count p : ℝ) * ε ≤ (πopt.1 ({p} : Set (t × t)) : ℝ) := by
      simpa [MeasureTheory.ProbabilityMeasure.measureReal_eq_coe_coeFn] using hεbound p
    have hadd_nonneg : 0 ≤ (added.count p : ℝ) * ε := by positivity
    dsimp [weight]
    linarith
  let πpertμ : Measure (t × t) :=
    Measure.sum fun p : t × t ↦ ENNReal.ofReal (weight p) • Measure.dirac p
  have hπpertSingleton : ∀ p : t × t, πpertμ {p} = ENNReal.ofReal (weight p) := by
    intro p
    -- Proof comment: the perturbed measure is defined atomwise, so its singleton mass is exactly
    -- the prescribed atom weight.
    simpa [πpertμ] using
      (Measure.sum_smul_dirac_singleton (f := fun q : t × t ↦ ENNReal.ofReal (weight q))
        (a := p))
  have hπpertRealSingleton : ∀ p : t × t, πpertμ.real {p} = weight p := by
    intro p
    rw [Measure.real_def, hπpertSingleton, ENNReal.toReal_ofReal (hweight_nonneg p)]
  have hrowBase :
      ∀ a : t, ∑ b : t, ((πopt.1 : Measure (t × t)).real {(a, b)}) =
        (P : Measure t).real {a} := by
    intro a
    have hfstSingleton := congrArg (fun μ : Measure t ↦ μ {a}) πopt.2.1
    change (((πopt.1 : Measure (t × t)).fst) {a}) = ((P : Measure t) {a}) at hfstSingleton
    rw [Measure.fst_apply (measurableSet_singleton a),
      MeasureTheory.measure_preimage_fst_singleton_eq_sum] at hfstSingleton
    -- Proof comment: the first marginal of the optimal coupling records each row sum of
    -- singleton masses.
    simpa [Measure.real_def, ENNReal.toReal_sum] using
      congrArg ENNReal.toReal hfstSingleton
  have hcolBase :
      ∀ b : t, ∑ a : t, ((πopt.1 : Measure (t × t)).real {(a, b)}) =
        (Q : Measure t).real {b} := by
    intro b
    have hsndSingleton := congrArg (fun μ : Measure t ↦ μ {b}) πopt.2.2
    change (((πopt.1 : Measure (t × t)).snd) {b}) = ((Q : Measure t) {b}) at hsndSingleton
    rw [Measure.snd_apply (measurableSet_singleton b),
      MeasureTheory.measure_preimage_snd_singleton_eq_sum] at hsndSingleton
    -- Proof comment: the second marginal of the optimal coupling records each column sum of
    -- singleton masses.
    simpa [Measure.real_def, ENNReal.toReal_sum] using
      congrArg ENNReal.toReal hsndSingleton
  have rowCountSum :
      ∀ a : t, ∀ pairs : List (t × t), ∑ b : t, List.count (a, b) pairs = leftEndpointCount a pairs := by
    intro a pairs
    induction pairs with
    | nil =>
        simp [leftEndpointCount]
    | cons p pairs ih =>
        rcases p with ⟨x, y⟩
        by_cases hxa : x = a
        · subst hxa
          calc
            ∑ b : t, List.count (x, b) ((x, y) :: pairs) =
                ∑ b : t, ((if b = y then 1 else 0) + List.count (x, b) pairs) := by
              refine Finset.sum_congr rfl ?_
              intro b hb
              by_cases hby : b = y
              · subst hby
                simp [Nat.add_comm]
              · have hneq : (x, b) ≠ (x, y) := by
                  intro h
                  exact hby (Prod.mk.inj h).2
                have hyb : y ≠ b := by simpa [eq_comm] using hby
                simpa [List.count_cons, hneq, hyb, Nat.add_comm]
            _ = (∑ b : t, if b = y then 1 else 0) + ∑ b : t, List.count (x, b) pairs := by
              rw [Finset.sum_add_distrib]
            _ = 1 + ∑ b : t, List.count (x, b) pairs := by
              simp
            _ = 1 + leftEndpointCount x pairs := by rw [ih]
            _ = leftEndpointCount x ((x, y) :: pairs) := by
              simp [leftEndpointCount, Nat.add_comm]
        · simp [leftEndpointCount, ih, hxa]
  have colCountSum :
      ∀ b : t, ∀ pairs : List (t × t), ∑ a : t, List.count (a, b) pairs = rightEndpointCount b pairs := by
    intro b pairs
    induction pairs with
    | nil =>
        simp [rightEndpointCount]
    | cons p pairs ih =>
        rcases p with ⟨x, y⟩
        by_cases hyb : y = b
        · subst hyb
          calc
            ∑ a : t, List.count (a, y) ((x, y) :: pairs) =
                ∑ a : t, ((if a = x then 1 else 0) + List.count (a, y) pairs) := by
              refine Finset.sum_congr rfl ?_
              intro a ha
              by_cases hax : a = x
              · subst hax
                simp [Nat.add_comm]
              · have hneq : (a, y) ≠ (x, y) := by
                  intro h
                  exact hax (Prod.mk.inj h).1
                have hxa : x ≠ a := by simpa [eq_comm] using hax
                simpa [List.count_cons, hneq, hxa, Nat.add_comm]
            _ = (∑ a : t, if a = x then 1 else 0) + ∑ a : t, List.count (a, y) pairs := by
              rw [Finset.sum_add_distrib]
            _ = 1 + ∑ a : t, List.count (a, y) pairs := by
              simp
            _ = 1 + rightEndpointCount y pairs := by rw [ih]
            _ = rightEndpointCount y ((x, y) :: pairs) := by
              simp [rightEndpointCount, Nat.add_comm]
        · simp [rightEndpointCount, ih, hyb]
  have countWeightedSum :
      ∀ pairs : List (t × t), ∀ f : t × t → ℝ,
        ∑ p : t × t, (List.count p pairs : ℝ) * f p = (pairs.map f).sum := by
    intro pairs f
    induction pairs with
    | nil =>
        simp
    | cons p pairs ih =>
        simp [List.count_cons, ih, Finset.sum_add_distrib, add_mul, add_assoc, add_left_comm,
          add_comm]
  have hrowWeight :
      ∀ a : t, ∑ b : t, weight (a, b) = (P : Measure t).real {a} := by
    intro a
    have haddRow :
        ∑ b : t, ((added.count (a, b) : ℝ) * ε) =
          (leftEndpointCount a added : ℝ) * ε := by
      have hcountNat :
          ∑ b : t, List.count (a, b) added = leftEndpointCount a added :=
        by
          exact rowCountSum a added
      have hcount :
          ∑ b : t, (added.count (a, b) : ℝ) = (leftEndpointCount a added : ℝ) := by
        exact_mod_cast hcountNat
      calc
        ∑ b : t, ((added.count (a, b) : ℝ) * ε) =
            (∑ b : t, (added.count (a, b) : ℝ)) * ε := by
          rw [Finset.sum_mul]
        _ = (leftEndpointCount a added : ℝ) * ε := by rw [hcount]
    have hremoveRow :
        ∑ b : t, ((removable.count (a, b) : ℝ) * ε) =
          (leftEndpointCount a removable : ℝ) * ε := by
      have hcountNat :
          ∑ b : t, List.count (a, b) removable = leftEndpointCount a removable :=
        by
          exact rowCountSum a removable
      have hcount :
          ∑ b : t, (removable.count (a, b) : ℝ) = (leftEndpointCount a removable : ℝ) := by
        exact_mod_cast hcountNat
      calc
        ∑ b : t, ((removable.count (a, b) : ℝ) * ε) =
            (∑ b : t, (removable.count (a, b) : ℝ)) * ε := by
          rw [Finset.sum_mul]
        _ = (leftEndpointCount a removable : ℝ) * ε := by rw [hcount]
    have hbalanceR :
        (leftEndpointCount a added : ℝ) = (leftEndpointCount a removable : ℝ) := by
      exact_mod_cast hendpointBalance.1 a
    -- Proof comment: row sums are unchanged because the added and removed atomic corrections have
    -- identical left-endpoint multiplicities.
    calc
      ∑ b : t, weight (a, b) =
          ∑ b : t, ((πopt.1 : Measure (t × t)).real {(a, b)}) +
            ∑ b : t, ((added.count (a, b) : ℝ) * ε) -
            ∑ b : t, ((removable.count (a, b) : ℝ) * ε) := by
        simp [weight, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (P : Measure t).real {a} +
            (leftEndpointCount a added : ℝ) * ε -
            (leftEndpointCount a removable : ℝ) * ε := by
        rw [hrowBase, haddRow, hremoveRow]
      _ = (P : Measure t).real {a} +
            (leftEndpointCount a removable : ℝ) * ε -
            (leftEndpointCount a removable : ℝ) * ε := by
        rw [hbalanceR]
      _ = (P : Measure t).real {a} := by
        ring
  have hcolWeight :
      ∀ b : t, ∑ a : t, weight (a, b) = (Q : Measure t).real {b} := by
    intro b
    have haddCol :
        ∑ a : t, ((added.count (a, b) : ℝ) * ε) =
          (rightEndpointCount b added : ℝ) * ε := by
      have hcountNat :
          ∑ a : t, List.count (a, b) added = rightEndpointCount b added :=
        by
          exact colCountSum b added
      have hcount :
          ∑ a : t, (added.count (a, b) : ℝ) = (rightEndpointCount b added : ℝ) := by
        exact_mod_cast hcountNat
      calc
        ∑ a : t, ((added.count (a, b) : ℝ) * ε) =
            (∑ a : t, (added.count (a, b) : ℝ)) * ε := by
          rw [Finset.sum_mul]
        _ = (rightEndpointCount b added : ℝ) * ε := by rw [hcount]
    have hremoveCol :
        ∑ a : t, ((removable.count (a, b) : ℝ) * ε) =
          (rightEndpointCount b removable : ℝ) * ε := by
      have hcountNat :
          ∑ a : t, List.count (a, b) removable = rightEndpointCount b removable :=
        by
          exact colCountSum b removable
      have hcount :
          ∑ a : t, (removable.count (a, b) : ℝ) = (rightEndpointCount b removable : ℝ) := by
        exact_mod_cast hcountNat
      calc
        ∑ a : t, ((removable.count (a, b) : ℝ) * ε) =
            (∑ a : t, (removable.count (a, b) : ℝ)) * ε := by
          rw [Finset.sum_mul]
        _ = (rightEndpointCount b removable : ℝ) * ε := by rw [hcount]
    have hbalanceR :
        (rightEndpointCount b added : ℝ) = (rightEndpointCount b removable : ℝ) := by
      exact_mod_cast hendpointBalance.2 b
    -- Proof comment: the same endpoint-count bookkeeping preserves every column sum.
    calc
      ∑ a : t, weight (a, b) =
          ∑ a : t, ((πopt.1 : Measure (t × t)).real {(a, b)}) +
            ∑ a : t, ((added.count (a, b) : ℝ) * ε) -
            ∑ a : t, ((removable.count (a, b) : ℝ) * ε) := by
        simp [weight, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (Q : Measure t).real {b} +
            (rightEndpointCount b added : ℝ) * ε -
            (rightEndpointCount b removable : ℝ) * ε := by
        rw [hcolBase, haddCol, hremoveCol]
      _ = (Q : Measure t).real {b} +
            (rightEndpointCount b removable : ℝ) * ε -
            (rightEndpointCount b removable : ℝ) * ε := by
        rw [hbalanceR]
      _ = (Q : Measure t).real {b} := by
        ring
  have hfstPert : πpertμ.fst = (P : Measure t) := by
    refine Measure.ext_of_singleton ?_
    intro a
    -- Proof comment: the first marginal singleton masses are exactly the row sums of the atomic
    -- weights, which we already matched to `P`.
    calc
      πpertμ.fst {a} = πpertμ (Prod.fst ⁻¹' {a}) := by
        rw [Measure.fst_apply (measurableSet_singleton a)]
      _ = ∑ b : t, πpertμ {(a, b)} := by
        simpa using MeasureTheory.measure_preimage_fst_singleton_eq_sum πpertμ a
      _ = ∑ b : t, ENNReal.ofReal (weight (a, b)) := by
        refine Finset.sum_congr rfl ?_
        intro b hb
        rw [hπpertSingleton]
      _ = ENNReal.ofReal (∑ b : t, weight (a, b)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg]
        intro b hb
        exact hweight_nonneg (a, b)
      _ = ENNReal.ofReal ((P : Measure t).real {a}) := by rw [hrowWeight]
      _ = (P : Measure t) {a} := by
        simp [Measure.real_def]
  have hsndPert : πpertμ.snd = (Q : Measure t) := by
    refine Measure.ext_of_singleton ?_
    intro b
    -- Proof comment: the second marginal singleton masses are the column sums of the same atomic
    -- weights, so the endpoint balance also recovers `Q`.
    calc
      πpertμ.snd {b} = πpertμ (Prod.snd ⁻¹' {b}) := by
        rw [Measure.snd_apply (measurableSet_singleton b)]
      _ = ∑ a : t, πpertμ {(a, b)} := by
        simpa using MeasureTheory.measure_preimage_snd_singleton_eq_sum πpertμ b
      _ = ∑ a : t, ENNReal.ofReal (weight (a, b)) := by
        refine Finset.sum_congr rfl ?_
        intro a ha
        rw [hπpertSingleton]
      _ = ENNReal.ofReal (∑ a : t, weight (a, b)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg]
        intro a ha
        exact hweight_nonneg (a, b)
      _ = ENNReal.ofReal ((Q : Measure t).real {b}) := by rw [hcolWeight]
      _ = (Q : Measure t) {b} := by
        simp [Measure.real_def]
  have hπpertProb : IsProbabilityMeasure πpertμ := by
    refine IsProbabilityMeasure.mk ?_
    -- Proof comment: one exact marginal equality is enough to recover total mass `1` for the
    -- perturbed atomic measure.
    calc
      πpertμ Set.univ = πpertμ.fst Set.univ := by
        symm
        rw [Measure.fst_apply MeasurableSet.univ]
        simp
      _ = (P : Measure t) Set.univ := by rw [hfstPert]
      _ = 1 := by simp
  let πpert : Coupling P Q := ⟨⟨πpertμ, hπpertProb⟩, ⟨hfstPert, hsndPert⟩⟩
  let htfin : t.Finite := Set.toFinite t
  have hπpertCost_lt_top :
      ∫⁻ z : t × t, ENNReal.ofReal (dist z.1 z.2)
          ∂((πpert.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) < ∞ :=
    finiteCoupling_cost_lt_top (htfin := htfin) πpert
  have hπpertCostReal :
      (∫⁻ z : t × t, ENNReal.ofReal (dist z.1 z.2)
          ∂((πpert.1 : ProbabilityMeasure (t × t)) : Measure (t × t))).toReal =
        ∫ z : t × t, dist z.1 z.2 ∂πpertμ := by
    -- Proof comment: on the finite product space, the nonnegative transport integrand has the
    -- same ordinary integral as the `toReal` of its `lintegral`.
    symm
    exact MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun z ↦ dist_nonneg)
      ((continuous_fst.dist continuous_snd).aestronglyMeasurable)
  have hπoptCostSum :
      ∫ z : t × t, dist z.1 z.2
          ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) =
        ∑ p : t × t, (πopt.1 ({p} : Set (t × t)) : ℝ) * pairTransportCost p := by
    -- Proof comment: the optimal coupling cost is the finite weighted sum of singleton masses
    -- times transport costs.
    simpa [pairTransportCost, smul_eq_mul] using
      (MeasureTheory.integral_fintype
        (μ := ((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)))
        (f := fun p : t × t ↦ dist p.1 p.2)
        (MeasureTheory.Integrable.of_finite :
          Integrable (fun p : t × t ↦ dist p.1 p.2)
            (((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)))))
  have hπpertCostSum :
      ∫ z : t × t, dist z.1 z.2 ∂πpertμ =
        ∑ p : t × t, weight p * pairTransportCost p := by
    calc
      ∫ z : t × t, dist z.1 z.2 ∂πpertμ =
          ∑ p : t × t, πpertμ.real {p} * dist p.1 p.2 := by
        simpa [smul_eq_mul] using
          (MeasureTheory.integral_fintype (μ := πpertμ)
            (f := fun p : t × t ↦ dist p.1 p.2)
            (MeasureTheory.Integrable.of_finite :
              Integrable (fun p : t × t ↦ dist p.1 p.2) πpertμ))
      _ = ∑ p : t × t, weight p * pairTransportCost p := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        rw [hπpertRealSingleton]
        simp [pairTransportCost]
  have haddContribution :
      ∑ p : t × t, (((added.count p : ℝ) * ε) * pairTransportCost p) =
        ε * (added.map pairTransportCost).sum := by
    have hcountCost :
        ∑ p : t × t, (List.count p added : ℝ) * pairTransportCost p =
          (added.map pairTransportCost).sum := by
      exact countWeightedSum added pairTransportCost
    calc
      ∑ p : t × t, (((added.count p : ℝ) * ε) * pairTransportCost p) =
          ∑ p : t × t, ε * ((added.count p : ℝ) * pairTransportCost p) := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        ring
      _ = ε * ∑ p : t × t, (added.count p : ℝ) * pairTransportCost p := by
        rw [Finset.mul_sum]
      _ = ε * (added.map pairTransportCost).sum := by
        rw [hcountCost]
  have hremoveContribution :
      ∑ p : t × t, (((removable.count p : ℝ) * ε) * pairTransportCost p) =
        ε * (removable.map pairTransportCost).sum := by
    have hcountCost :
        ∑ p : t × t, (List.count p removable : ℝ) * pairTransportCost p =
          (removable.map pairTransportCost).sum := by
      exact countWeightedSum removable pairTransportCost
    calc
      ∑ p : t × t, (((removable.count p : ℝ) * ε) * pairTransportCost p) =
          ∑ p : t × t, ε * ((removable.count p : ℝ) * pairTransportCost p) := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        ring
      _ = ε * ∑ p : t × t, (removable.count p : ℝ) * pairTransportCost p := by
        rw [Finset.mul_sum]
      _ = ε * (removable.map pairTransportCost).sum := by
        rw [hcountCost]
  have hπpertCostFormula :
      ∫ z : t × t, dist z.1 z.2 ∂πpertμ =
        ∫ z : t × t, dist z.1 z.2
          ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) +
            ε * ((added.map pairTransportCost).sum - (removable.map pairTransportCost).sum) := by
    calc
      ∫ z : t × t, dist z.1 z.2 ∂πpertμ =
          ∑ p : t × t, weight p * pairTransportCost p := hπpertCostSum
      _ =
          ∑ p : t × t, (πopt.1 ({p} : Set (t × t)) : ℝ) * pairTransportCost p +
            ∑ p : t × t, (((added.count p : ℝ) * ε) * pairTransportCost p) -
            ∑ p : t × t, (((removable.count p : ℝ) * ε) * pairTransportCost p) := by
        calc
          ∑ p : t × t, weight p * pairTransportCost p =
              ∑ p : t × t,
                ((((πopt.1 ({p} : Set (t × t)) : ℝ)) * pairTransportCost p) +
                  (((added.count p : ℝ) * ε) * pairTransportCost p) -
                  (((removable.count p : ℝ) * ε) * pairTransportCost p)) := by
            refine Finset.sum_congr rfl ?_
            intro p hp
            dsimp [weight]
            ring
          _ =
              ∑ p : t × t, (πopt.1 ({p} : Set (t × t)) : ℝ) * pairTransportCost p +
                ∑ p : t × t, (((added.count p : ℝ) * ε) * pairTransportCost p) -
                ∑ p : t × t, (((removable.count p : ℝ) * ε) * pairTransportCost p) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ =
          ∫ z : t × t, dist z.1 z.2
            ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) +
              ε * ((added.map pairTransportCost).sum - (removable.map pairTransportCost).sum) := by
        rw [← hπoptCostSum, haddContribution, hremoveContribution]
        ring
  have hπpertCost_lt :
      ∫ z : t × t, dist z.1 z.2 ∂πpertμ <
        ∫ z : t × t, dist z.1 z.2
          ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
    have hdelta_neg :
        ε * ((added.map pairTransportCost).sum - (removable.map pairTransportCost).sum) < 0 := by
      have hdrop_neg :
          (added.map pairTransportCost).sum - (removable.map pairTransportCost).sum < 0 := by
        linarith [hcostDrop]
      exact mul_neg_of_pos_of_neg hεpos hdrop_neg
    -- Proof comment: the cost change is the positive scale `ε` times the negative path-drop
    -- quantity, so the perturbed coupling is strictly cheaper.
    rw [hπpertCostFormula]
    linarith
  have hwasserstein_ne_top : wassersteinDistance P Q ≠ ∞ := by
    exact ne_of_lt (finiteSubtype_wassersteinDistance_lt_top htfin P Q)
  have hwasserstein_le_pert :
      wassersteinDistance P Q ≤
        ∫⁻ z : t × t, ENNReal.ofReal (dist z.1 z.2)
          ∂((πpert.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
    -- Proof comment: the perturbed measure is still a coupling of `P` and `Q`, so its cost lies
    -- above the defining infimum.
    rw [wassersteinDistance]
    exact sInf_le ⟨πpert, rfl⟩
  have hwasserstein_real_le :
      (wassersteinDistance P Q).toReal ≤
        ∫ z : t × t, dist z.1 z.2 ∂πpertμ := by
    have hle_ofReal :
        ENNReal.ofReal ((wassersteinDistance P Q).toReal) ≤
          ∫⁻ z : t × t, ENNReal.ofReal (dist z.1 z.2)
            ∂((πpert.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
      simpa [ENNReal.ofReal_toReal hwasserstein_ne_top] using hwasserstein_le_pert
    rw [← hπpertCostReal]
    exact (ENNReal.ofReal_le_iff_le_toReal (ne_of_lt hπpertCost_lt_top)).1 hle_ofReal
  have hπpertCost_lt_wasserstein :
      ∫ z : t × t, dist z.1 z.2 ∂πpertμ < (wassersteinDistance P Q).toReal := by
    calc
      ∫ z : t × t, dist z.1 z.2 ∂πpertμ <
          ∫ z : t × t, dist z.1 z.2
            ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := hπpertCost_lt
      _ = (wassersteinDistance P Q).toReal := hπoptCost
  exact (not_lt_of_ge hwasserstein_real_le) hπpertCost_lt_wasserstein

/-- The right endpoint of a slack support atom of an optimal finite coupling is unreachable from
its left endpoint in the alternating tight/support graph. -/
private theorem slackSupportAtomNotReachable
    {t : Set E} [Fintype t] (P Q : ProbabilityMeasure t)
    (πopt : Coupling P Q) (πμ : Measure (t × t)) {x₀ y₀ : t}
    {g₀ : t → ℝ} {step : Sum t t → Sum t t → Prop}
    (hπμ : πμ = ((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)))
    (hπoptCost :
      ∫ z : t × t, dist z.1 z.2 ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) =
        (wassersteinDistance P Q).toReal)
    (hg₀feas : ∀ x y, g₀ x + (-g₀ y) ≤ dist x y)
    (hxy_mass : ((πopt.1 : Measure (t × t)) {(x₀, y₀)}) ≠ 0)
    (hslackG₀ : g₀ x₀ - g₀ y₀ < dist x₀ y₀)
    (hstep_tight : ∀ x y, step (Sum.inl x) (Sum.inr y) ↔ g₀ x - g₀ y = dist x y)
    (hstep_support : ∀ x y, step (Sum.inr y) (Sum.inl x) ↔ πμ {(x, y)} ≠ 0)
    (hstep_right_right : ∀ y y' : t, ¬ step (Sum.inr y) (Sum.inr y'))
    (hstep_left_left : ∀ x x' : t, ¬ step (Sum.inl x) (Sum.inl x')) :
    ¬ Relation.ReflTransGen step (Sum.inl x₀) (Sum.inr y₀) := by
  intro hy₀Reach
  -- Proof comment: the explicit list-valued alternating witness packages exactly the data needed
  -- for the finite atomic perturbation contradiction.
  have hpathData : ReachableRightData g₀ πμ x₀ y₀ :=
    reachableRightData_of_reflTransGen hstep_left_left hstep_right_right hstep_tight
      hstep_support hy₀Reach
  exact reachableRightDataAtomicPerturbationContradictsOptimality
    (P := P) (Q := Q) (πopt := πopt) (πμ := πμ) (x := x₀) (y := y₀) hpathData
    hπμ hπoptCost hg₀feas hxy_mass hslackG₀

/-- The real Wasserstein cost on a finite metric subtype is at most the supremum of the anchored
Lipschitz objectives. -/
private theorem wassersteinDistanceToReal_le_sSupAnchoredDual
    {t : Set E} (htfin : t.Finite) (a₀ : t) (P Q : ProbabilityMeasure t)
    (πopt : Coupling P Q)
    (hπoptCost :
      ∫ z : t × t, dist z.1 z.2 ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) =
        (wassersteinDistance P Q).toReal)
    {u v : t → ℝ}
    (hfeas : ∀ x y, u x + v y ≤ dist x y)
    (hmax :
      ∀ u' v' : t → ℝ, (∀ x y, u' x + v' y ≤ dist x y) →
        ∫ x, u' x ∂(P : Measure t) + ∫ y, v' y ∂(Q : Measure t) ≤
          ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t)) :
    (wassersteinDistance P Q).toReal ≤
      sSup {r : ℝ | ∃ g : t → ℝ,
        g a₀ = 0 ∧
          LipschitzWith 1 g ∧
          r = ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t)} := by
  classical
  -- Local instance justification (proof-local temporary data): the finite enumeration of this subtype requires a Fintype built from htfin.
  letI : Fintype t := htfin.fintype
  let dualSet : Set ℝ :=
    {r : ℝ | ∃ g : t → ℝ,
      g a₀ = 0 ∧
        LipschitzWith 1 g ∧
        r = ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t)}
  have hobjSup :
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) = sSup dualSet := by
    -- Proof comment: pair maximality already identifies the current objective with the anchored
    -- dual supremum, so the remaining work is only the reverse inequality from the primal side.
    simpa [dualSet] using
      maximizingPair_objective_eq_sSupAnchoredDual
        (htfin := htfin) (a₀ := a₀) (P := P) (Q := Q) hfeas hmax
  by_contra hdualLower
  push Not at hdualLower
  have hgap :
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) <
        ∫ z : t × t, dist z.1 z.2
          ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
    -- Proof comment: under the negated target, the maximizing pair objective is strictly below
    -- the cost of the chosen optimal coupling.
    rw [hobjSup]
    linarith
  obtain ⟨x₀, y₀, hxy_mass, hxy_slack⟩ :=
    positiveMassSlackAtom_of_objective_lt_cost
      (htfin := htfin) (π := πopt) hfeas hgap
  obtain ⟨g, hgLip, hu_le, hv_le, hu_eq, hv_eq, hobjEqG⟩ :=
    transportEnvelope_eq_on_positiveMarginals
      (htfin := htfin) (P := P) (Q := Q) hfeas hmax
  have hx₀P_mass : ((P : Measure t) {x₀}) ≠ 0 := by
    exact (coupling_positiveAtom_gives_positiveMarginals
      (htfin := htfin) (π := πopt) hxy_mass).1
  have hy₀Q_mass : ((Q : Measure t) {y₀}) ≠ 0 := by
    exact (coupling_positiveAtom_gives_positiveMarginals
      (htfin := htfin) (π := πopt) hxy_mass).2
  have hslackG : g x₀ - g y₀ < dist x₀ y₀ := by
    -- Proof comment: on every marginal atom seen by the slack support atom, the maximizing pair
    -- agrees with its Lipschitz envelope, so the slack transfers to that envelope.
    have hux₀ : u x₀ = g x₀ := hu_eq x₀ hx₀P_mass
    have hvy₀ : v y₀ = -g y₀ := hv_eq y₀ hy₀Q_mass
    linarith [hxy_slack]
  let g₀ : t → ℝ := fun x ↦ g x - g a₀
  have hg₀ : g₀ a₀ = 0 := by
    simp [g₀]
  have hg₀Lip : LipschitzWith 1 g₀ := by
    -- Proof comment: subtracting the anchor value preserves all pairwise differences, hence the
    -- same `1`-Lipschitz constant.
    refine (lipschitzWith_one_iff_norm_sub_le_dist (g := g₀)).2 ?_
    intro x y
    have hxy : ‖g x - g y‖ ≤ dist x y :=
      (lipschitzWith_one_iff_norm_sub_le_dist (g := g)).1 hgLip x y
    have hsame : g₀ x - g₀ y = g x - g y := by
      dsimp [g₀]
      ring
    simpa [hsame] using hxy
  have hg₀Eq :
      ∫ x, g₀ x ∂(P : Measure t) - ∫ y, g₀ y ∂(Q : Measure t) =
        ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t) := by
    have hPIntG : Integrable g (P : Measure t) := MeasureTheory.Integrable.of_finite
    have hQIntG : Integrable g (Q : Measure t) := MeasureTheory.Integrable.of_finite
    -- Proof comment: translating by the anchor value subtracts the same constant from both
    -- probability integrals, so the signed objective is unchanged.
    calc
      ∫ x, g₀ x ∂(P : Measure t) - ∫ y, g₀ y ∂(Q : Measure t) =
          (∫ x, g x ∂(P : Measure t) - ∫ x, g a₀ ∂(P : Measure t)) -
            (∫ y, g y ∂(Q : Measure t) - ∫ y, g a₀ ∂(Q : Measure t)) := by
        simp [g₀, MeasureTheory.integral_sub hPIntG (integrable_const _),
          MeasureTheory.integral_sub hQIntG (integrable_const _)]
      _ = ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t) := by
        simp
  have hslackG₀ : g₀ x₀ - g₀ y₀ < dist x₀ y₀ := by
    -- Proof comment: anchoring subtracts a common constant, so the strict slack survives.
    dsimp [g₀]
    linarith [hslackG]
  have hg₀Sup :
      ∫ x, g₀ x ∂(P : Measure t) - ∫ y, g₀ y ∂(Q : Measure t) = sSup dualSet := by
    -- Proof comment: the anchored envelope carries the same objective as the maximizing pair, and
    -- that pair objective already equals the anchored dual supremum.
    rw [hg₀Eq, ← hobjEqG, hobjSup]
  have hg₀Gap :
      ∫ x, g₀ x ∂(P : Measure t) - ∫ y, g₀ y ∂(Q : Measure t) <
        ∫ z : t × t, dist z.1 z.2
          ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
    rw [hg₀Sup, hπoptCost]
    exact hdualLower
  have hg₀feas : ∀ x y, g₀ x + (-g₀ y) ≤ dist x y := by
    intro x y
    -- Proof comment: every anchored `1`-Lipschitz witness defines a feasible pair
    -- `(g₀, fun y ↦ -g₀ y)` for the finite dual problem.
    have hxy : ‖g₀ x - g₀ y‖ ≤ dist x y :=
      (lipschitzWith_one_iff_norm_sub_le_dist (g := g₀)).1 hg₀Lip x y
    have hle : g₀ x + (-g₀ y) ≤ ‖g₀ x - g₀ y‖ := by
      simpa [sub_eq_add_neg] using (le_abs_self (g₀ x - g₀ y))
    exact le_trans hle hxy
  have hg₀max :
      ∀ u' v' : t → ℝ, (∀ x y, u' x + v' y ≤ dist x y) →
        ∫ x, u' x ∂(P : Measure t) + ∫ y, v' y ∂(Q : Measure t) ≤
          ∫ x, g₀ x ∂(P : Measure t) + ∫ y, (-g₀ y) ∂(Q : Measure t) := by
    intro u' v' hfeas'
    -- Proof comment: the anchored envelope pair has the same objective as the original
    -- maximizing pair, so it inherits the same maximality property.
    have hbase := hmax u' v' hfeas'
    have hg₀Obj :
        ∫ x, g₀ x ∂(P : Measure t) + ∫ y, (-g₀ y) ∂(Q : Measure t) =
          ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) := by
      calc
        ∫ x, g₀ x ∂(P : Measure t) + ∫ y, (-g₀ y) ∂(Q : Measure t) =
            ∫ x, g₀ x ∂(P : Measure t) - ∫ y, g₀ y ∂(Q : Measure t) := by
          rw [MeasureTheory.integral_neg]
          ring
        _ = ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t) := hg₀Eq
        _ = ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) := hobjEqG.symm
    linarith
  let πμ : Measure (t × t) := ((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t))
  let step : Sum t t → Sum t t → Prop := fun a b ↦
    match a, b with
    | Sum.inl x, Sum.inr y => g₀ x - g₀ y = dist x y
    | Sum.inr y, Sum.inl x => πμ {(x, y)} ≠ 0
    | _, _ => False
  let A : Set t := {x | Relation.ReflTransGen step (Sum.inl x₀) (Sum.inl x)}
  let B : Set t := {y | Relation.ReflTransGen step (Sum.inl x₀) (Sum.inr y)}
  have hx₀A : x₀ ∈ A := by
    -- Proof comment: the start vertex is reachable from itself by reflexivity.
    exact Relation.ReflTransGen.refl
  have hA : ∀ x, x ∈ A ↔ Relation.ReflTransGen step (Sum.inl x₀) (Sum.inl x) := by
    intro x
    rfl
  have hB : ∀ y, y ∈ B ↔ Relation.ReflTransGen step (Sum.inl x₀) (Sum.inr y) := by
    intro y
    rfl
  have hstep_tight : ∀ x y, step (Sum.inl x) (Sum.inr y) ↔ g₀ x - g₀ y = dist x y := by
    intro x y
    simp [step]
  have hstep_support : ∀ x y, step (Sum.inr y) (Sum.inl x) ↔ πμ {(x, y)} ≠ 0 := by
    intro x y
    simp [step]
  have hstep_right_right : ∀ y y' : t, ¬ step (Sum.inr y) (Sum.inr y') := by
    intro y y'
    simp [step]
  have hstep_left_left : ∀ x x' : t, ¬ step (Sum.inl x) (Sum.inl x') := by
    intro x x'
    simp [step]
  have hy₀_not_reachable : ¬ Relation.ReflTransGen step (Sum.inl x₀) (Sum.inr y₀) := by
    exact slackSupportAtomNotReachable (P := P) (Q := Q) (πopt := πopt) (πμ := πμ)
      (x₀ := x₀) (y₀ := y₀) (g₀ := g₀) (step := step) rfl hπoptCost hg₀feas hxy_mass
      hslackG₀ hstep_tight hstep_support hstep_right_right hstep_left_left
  have hy₀_not_B : y₀ ∉ B := by
    -- Proof comment: the right reachable set is defined exactly by the reduced-cost reachability
    -- relation, so the alternating-path perturbation excludes `y₀`.
    intro hy₀B
    exact hy₀_not_reachable (by simpa [B] using hy₀B)
  have hcrossSlack :
      ∀ x ∈ A, ∀ y ∉ B, g₀ x + (-g₀ y) < dist x y := by
    -- Proof comment: this is the abstract cut consequence of the reduced-cost graph definition.
    exact tightSupportReachabilityCrossSlack hg₀feas hstep_tight hA hB
  have hAmeas : MeasurableSet A := (Set.toFinite A).measurableSet
  have hBmeas : MeasurableSet B := (Set.toFinite B).measurableSet
  have hPA :
      ((P : Measure t).real A) = πμ.real (A ×ˢ (Set.univ : Set t)) := by
    -- Proof comment: the first marginal identity rewrites the `P`-mass of `A` as the coupling
    -- mass of the left rectangle `A × univ`.
    calc
      ((P : Measure t).real A) = ENNReal.toReal ((P : Measure t) A) := by
        rw [Measure.real_def]
      _ = ENNReal.toReal (πμ.fst A) := by rw [← πopt.2.1]
      _ = ENNReal.toReal (πμ (Prod.fst ⁻¹' A)) := by rw [Measure.fst_apply hAmeas]
      _ = ENNReal.toReal (πμ (A ×ˢ (Set.univ : Set t))) := by
        rw [show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set t) by
          ext z
          simp]
      _ = πμ.real (A ×ˢ (Set.univ : Set t)) := by
        rw [Measure.real_def]
  have hQB :
      ((Q : Measure t).real B) = πμ.real ((Set.univ : Set t) ×ˢ B) := by
    -- Proof comment: the second marginal identity gives the analogous rectangle formula for `Q`.
    calc
      ((Q : Measure t).real B) = ENNReal.toReal ((Q : Measure t) B) := by
        rw [Measure.real_def]
      _ = ENNReal.toReal (πμ.snd B) := by rw [← πopt.2.2]
      _ = ENNReal.toReal (πμ (Prod.snd ⁻¹' B)) := by rw [Measure.snd_apply hBmeas]
      _ = ENNReal.toReal (πμ ((Set.univ : Set t) ×ˢ B)) := by
        rw [show Prod.snd ⁻¹' B = (Set.univ : Set t) ×ˢ B by
          ext z
          simp]
      _ = πμ.real ((Set.univ : Set t) ×ˢ B) := by
        rw [Measure.real_def]
  have hAB_disjoint : Disjoint (A ×ˢ B : Set (t × t)) (A ×ˢ Bᶜ) := by
    rw [Set.disjoint_left]
    intro z hzAB hzABc
    exact hzABc.2 hzAB.2
  have hAcB_disjoint : Disjoint (A ×ˢ B : Set (t × t)) (Aᶜ ×ˢ B) := by
    rw [Set.disjoint_left]
    intro z hzAB hzAcB
    exact hzAcB.1 hzAB.1
  have hPA_split :
      πμ.real (A ×ˢ (Set.univ : Set t)) =
        πμ.real (A ×ˢ B : Set (t × t)) + πμ.real (A ×ˢ Bᶜ : Set (t × t)) := by
    -- Proof comment: the left rectangle splits into the reachable-right part and its complement.
    rw [show (A ×ˢ (Set.univ : Set t) : Set (t × t)) = (A ×ˢ B) ∪ (A ×ˢ Bᶜ) by
      ext z
      by_cases hzB : z.2 ∈ B <;> simp [hzB]]
    exact MeasureTheory.measureReal_union hAB_disjoint (hAmeas.prod hBmeas.compl)
  have hQB_split :
      πμ.real ((Set.univ : Set t) ×ˢ B) =
        πμ.real (A ×ˢ B : Set (t × t)) + πμ.real (Aᶜ ×ˢ B : Set (t × t)) := by
    -- Proof comment: the right rectangle splits according to whether the left endpoint is
    -- reachable from `x₀`.
    rw [show ((Set.univ : Set t) ×ˢ B : Set (t × t)) = (A ×ˢ B) ∪ (Aᶜ ×ˢ B) by
      ext z
      by_cases hzA : z.1 ∈ A <;> simp [hzA]]
    exact MeasureTheory.measureReal_union hAcB_disjoint (hAmeas.compl.prod hBmeas)
  have hAcB_zero : πμ.real (Aᶜ ×ˢ B : Set (t × t)) = 0 := by
    -- Proof comment: the reachable-right set is predecessor-closed under support edges.
    exact tightSupportReachabilityRectangleZero (πμ := πμ) hA hB hstep_support
  have hxy_subset : ({(x₀, y₀)} : Set (t × t)) ⊆ A ×ˢ Bᶜ := by
    intro z hz
    have hzEq : z = (x₀, y₀) := by simpa using hz
    subst z
    exact ⟨hx₀A, hy₀_not_B⟩
  have hABc_pos : 0 < πμ.real (A ×ˢ Bᶜ : Set (t × t)) := by
    -- Proof comment: the original slack support atom lies in the cross rectangle `A × Bᶜ`, so
    -- that rectangle carries strictly positive coupling mass.
    have hsingleton_pos : 0 < πμ.real ({(x₀, y₀)} : Set (t × t)) := by
      exact ENNReal.toReal_pos hxy_mass (measure_ne_top _ _)
    exact lt_of_lt_of_le hsingleton_pos (MeasureTheory.measureReal_mono hxy_subset)
  have hmassGap : ((Q : Measure t).real B) < ((P : Measure t).real A) := by
    -- Proof comment: the reachable-right rectangle has no mass from unreachable left vertices,
    -- while the cross rectangle contains the positive slack atom `(x₀, y₀)`.
    rw [hPA, hQB, hPA_split, hQB_split, hAcB_zero]
    have hAB_nonneg : 0 ≤ πμ.real (A ×ˢ B : Set (t × t)) := MeasureTheory.measureReal_nonneg
    linarith
  exact False.elim <|
    cutGap_contradictsTransportPotentialMaximality
      (htfin := htfin) (P := P) (Q := Q) (u := g₀) (v := fun y ↦ -g₀ y) hg₀feas hg₀max
      hmassGap hcrossSlack

/-- Finite strong duality already provides an exact feasible
transport-potential pair, independently of any chosen optimal coupling. -/
private theorem existsExactTransportPotentialPair
    {t : Set E} (htfin : t.Finite) (P Q : ProbabilityMeasure t) :
    ∃ u v : t → ℝ,
      (∀ x y, u x + v y ≤ dist x y) ∧
        (wassersteinDistance P Q).toReal =
          ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) := by
  obtain ⟨u, v, hfeas, hmax⟩ :=
    existsMaximizingTransportPotentialPair (htfin := htfin) P Q
  obtain ⟨πopt, hπoptCost⟩ := optimalFiniteCoupling_cost_eq_toReal (htfin := htfin) P Q
  refine ⟨u, v, hfeas, ?_⟩
  have hupper :
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) ≤
        (wassersteinDistance P Q).toReal := by
    -- Proof comment: weak duality against one cost-realizing coupling gives the easy direction
    -- of strong duality for the maximizing feasible pair.
    calc
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) ≤
          ∫ z : t × t, dist z.1 z.2
            ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
        exact transportPotentialPair_objective_le_couplingCost
          (htfin := htfin) (π := πopt) hfeas
      _ = (wassersteinDistance P Q).toReal := hπoptCost
  classical
  let a₀ : t := Classical.choice P.nonempty
  let dualSet : Set ℝ :=
    {r : ℝ | ∃ g : t → ℝ,
      g a₀ = 0 ∧
        LipschitzWith 1 g ∧
        r = ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t)}
  have hobjSup :
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) = sSup dualSet := by
    -- Proof comment: the maximizing feasible pair can be read as the maximizer of the anchored
    -- finite dual set via the previously extracted envelope witness.
    simpa [dualSet] using
      maximizingPair_objective_eq_sSupAnchoredDual
        (htfin := htfin) (a₀ := a₀) (P := P) (Q := Q) hfeas hmax
  have hlower :
      (wassersteinDistance P Q).toReal ≤
        ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) := by
    have hdualLower :
        (wassersteinDistance P Q).toReal ≤ sSup dualSet := by
      -- The finite reverse bound follows by ruling out a positive-mass slack atom.
      simpa [dualSet] using
        wassersteinDistanceToReal_le_sSupAnchoredDual
          (htfin := htfin) (a₀ := a₀) (P := P) (Q := Q) πopt hπoptCost hfeas hmax
    rw [hobjSup]
    exact hdualLower
  exact le_antisymm hlower hupper

/-- An optimal finite coupling admits feasible transport potentials whose sum equals the cost on
every positive-mass atom. -/
private theorem optimalFiniteCoupling_supportTightPotentials
    {t : Set E} (htfin : t.Finite) (P Q : ProbabilityMeasure t)
    (πopt : Coupling P Q)
    (hπoptCost :
      ∫ z : t × t, dist z.1 z.2 ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) =
        (wassersteinDistance P Q).toReal) :
    ∃ u v : t → ℝ,
      (∀ x y, u x + v y ≤ dist x y) ∧
        (∀ x y, ((πopt.1 : Measure (t × t)) {(x, y)}) ≠ 0 → u x + v y = dist x y) := by
  -- Route correction: the target is only the complementary-slackness wrapper. Once an exact
  -- feasible pair is available, the positive-mass atomwise tightness is already proved by the
  -- standalone slack lemma above.
  obtain ⟨u, v, hfeas, hobj⟩ := existsExactTransportPotentialPair (htfin := htfin) P Q
  refine ⟨u, v, hfeas, ?_⟩
  have hobjCost :
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) =
        ∫ z : t × t, dist z.1 z.2
          ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
    -- Proof comment: combine the exact dual-objective identity with the cost-realizer property of
    -- `πopt` to put the pair in the shape consumed by complementary slackness.
    linarith [hobj, hπoptCost]
  -- Proof comment: once the exact feasible pair and the exact cost identity are in place, the
  -- previously hoisted slack lemma gives tightness on every positive-mass atom of `πopt`.
  exact exactTransportPotentialPair_tight_on_positiveMass
    (htfin := htfin) (π := πopt) hfeas hobjCost

/-- An optimal finite coupling yields an anchored 1-Lipschitz potential attaining the real
Wasserstein cost. -/
private theorem existsExactAnchoredPotential_of_optimalFiniteCoupling
    {t : Set E} (htfin : t.Finite) (a₀ : t) (P Q : ProbabilityMeasure t) :
    ∃ g : t → ℝ,
      g a₀ = 0 ∧
        LipschitzWith 1 g ∧
        (wassersteinDistance P Q).toReal =
          ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t) := by
  obtain ⟨πopt, hπoptCost⟩ := optimalFiniteCoupling_cost_eq_toReal (htfin := htfin) P Q
  obtain ⟨u, v, hfeas, htight⟩ :=
    optimalFiniteCoupling_supportTightPotentials
      (htfin := htfin) (P := P) (Q := Q) πopt hπoptCost
  have hobj :
      (wassersteinDistance P Q).toReal =
        ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) := by
    -- Proof comment: support tightness upgrades the pair objective to the `πopt` transport cost,
    -- and the chosen coupling already realizes `(wassersteinDistance P Q).toReal`.
    calc
      (wassersteinDistance P Q).toReal =
          ∫ z : t × t, dist z.1 z.2
            ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
        symm
        exact hπoptCost
      _ =
          ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) := by
        symm
        exact supportTightPair_objective_eq_couplingCost
          (htfin := htfin) (π := πopt) htight
  -- Proof comment: once the exact feasible pair is available, the existing envelope-to-anchored
  -- bridge produces the desired anchored `1`-Lipschitz exact witness.
  exact existsExactAnchoredPotential_of_transportPotentialPair
    (htfin := htfin) (a₀ := a₀) (P := P) (Q := Q) hfeas hobj

/-- Every strict lower bound on the real Wasserstein cost of two finite laws is exceeded by the
objective of an anchored 1-Lipschitz potential. -/
private theorem existsAnchoredPotential_gt_of_lt_wassersteinDistance
    {t : Set E} (htfin : t.Finite) (a₀ : t) (P Q : ProbabilityMeasure t) :
    ∀ r : ℝ, r < (wassersteinDistance P Q).toReal →
      ∃ g : t → ℝ,
        g a₀ = 0 ∧
          LipschitzWith 1 g ∧
          r < ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t) := by
  intro r hr
  obtain ⟨g, hg₀, hgLip, hgEq⟩ :=
    existsExactAnchoredPotential_of_optimalFiniteCoupling
      (htfin := htfin) (a₀ := a₀) (P := P) (Q := Q)
  -- Proof comment: once one anchored witness realizes the exact finite Wasserstein value, the
  -- strict lower-bound version is the standard exact-witness handoff.
  exact existsAnchoredPotential_gt_of_lt_of_exactWitness
    (a₀ := a₀) (P := P) (Q := Q) ⟨g, hg₀, hgLip, hgEq⟩ r hr

/-- A maximizing anchored 1-Lipschitz potential on a finite metric subtype attains the real
Wasserstein cost. -/
private theorem maximizingAnchoredPotential_objective_eq_wassersteinDistance
    {t : Set E} (htfin : t.Finite) (a₀ : t) (P Q : ProbabilityMeasure t) {g : t → ℝ}
    (hg₀ : g a₀ = 0) (hgLip : LipschitzWith 1 g)
    (hgmax :
      ∀ h : t → ℝ, h a₀ = 0 → LipschitzWith 1 h →
        ∫ x, h x ∂(P : Measure t) - ∫ y, h y ∂(Q : Measure t) ≤
          ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t)) :
    (wassersteinDistance P Q).toReal =
      ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t) := by
  have hupper :
      ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t) ≤
        (wassersteinDistance P Q).toReal :=
    anchoredPotential_objective_le_wassersteinDistance
      (htfin := htfin) (a₀ := a₀) P Q hg₀ hgLip
  have hlower :
      (wassersteinDistance P Q).toReal ≤
        ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t) := by
    refine le_of_forall_lt ?_
    intro r hr
    obtain ⟨h, hh₀, hhLip, hlt⟩ :=
      existsAnchoredPotential_gt_of_lt_wassersteinDistance
        (htfin := htfin) (a₀ := a₀) (P := P) (Q := Q) r hr
    -- Proof comment: every strict lower bound is exceeded by an anchored feasible witness, and
    -- maximality of `g` forces that witness objective below the objective of `g`.
    exact lt_of_lt_of_le hlt (hgmax h hh₀ hhLip)
  -- Proof comment: weak duality gives the upper bound, and the strict lower witness
  -- upgrades maximality to the reverse inequality.
  exact le_antisymm hlower hupper

/-- A maximizing feasible pair of finite transport potentials attains the real Wasserstein cost. -/
private theorem maximizingTransportPotentialPair_objective_eq_wassersteinDistance
    {t : Set E} (htfin : t.Finite) (P Q : ProbabilityMeasure t) {u v : t → ℝ}
    (hfeas : ∀ x y, u x + v y ≤ dist x y)
    (hmax :
      ∀ u' v' : t → ℝ, (∀ x y, u' x + v' y ≤ dist x y) →
        ∫ x, u' x ∂(P : Measure t) + ∫ y, v' y ∂(Q : Measure t) ≤
          ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t)) :
    (wassersteinDistance P Q).toReal =
      ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) := by
  classical
  let a₀ : t := Classical.choice P.nonempty
  obtain ⟨g, hg₀, hgLip, hobjEq, hgmax⟩ :=
    maximizingTransportPotentialPair_inducesAnchoredPotential
      (htfin := htfin) (a₀ := a₀) (P := P) (Q := Q) hfeas hmax
  have hgmax' :
      ∀ h : t → ℝ, h a₀ = 0 → LipschitzWith 1 h →
        ∫ x, h x ∂(P : Measure t) - ∫ y, h y ∂(Q : Measure t) ≤
          ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t) := by
    intro h hh₀ hhLip
    rw [← hobjEq]
    exact hgmax h hh₀ hhLip
  have hgEq :
      (wassersteinDistance P Q).toReal =
        ∫ x, g x ∂(P : Measure t) - ∫ y, g y ∂(Q : Measure t) :=
    maximizingAnchoredPotential_objective_eq_wassersteinDistance
      (htfin := htfin) (a₀ := a₀) (P := P) (Q := Q) hg₀ hgLip hgmax'
  -- Proof comment: after reducing the pair maximizer to an anchored dual maximizer, the target
  -- equality is exactly the remaining anchored strong-duality statement.
  rw [hobjEq]
  exact hgEq

/-- On a finite metric subtype, a feasible pair of transport potentials attains the real
Wasserstein cost. -/
private theorem existsExactTransportPotentialPair_of_costRealizer
    {t : Set E} (htfin : t.Finite) (P Q : ProbabilityMeasure t) :
    ∃ u v : t → ℝ,
      (∀ x y, u x + v y ≤ dist x y) ∧
        (wassersteinDistance P Q).toReal =
          ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) := by
  exact existsExactTransportPotentialPair (htfin := htfin) P Q

/-- Given a finite coupling attaining the real Wasserstein cost, there exists a feasible pair
of transport potentials attaining that cost. -/
private theorem existsExactTransportPotentialPair_of_costOptimalCoupling
    {t : Set E} (htfin : t.Finite) {P Q : ProbabilityMeasure t}
    (πopt : Coupling P Q)
    (hπoptCost :
      ∫ z : t × t, dist z.1 z.2 ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) =
        (wassersteinDistance P Q).toReal) :
    ∃ u v : t → ℝ,
      (∀ x y, u x + v y ≤ dist x y) ∧
        (wassersteinDistance P Q).toReal =
          ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) := by
  exact existsExactTransportPotentialPair (htfin := htfin) P Q

/-- An optimal finite coupling gives a feasible pair of transport potentials attaining the real
Wasserstein cost. -/
private theorem existsExactTransportPotentialPair_of_optimalFiniteCoupling
    {t : Set E} (htfin : t.Finite) (P Q : ProbabilityMeasure t) :
    ∃ u v : t → ℝ,
      (∀ x y, u x + v y ≤ dist x y) ∧
        (wassersteinDistance P Q).toReal =
          ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) := by
  obtain ⟨πopt, hπoptCost⟩ := optimalFiniteCoupling_cost_eq_toReal (htfin := htfin) P Q
  -- Proof comment: the public optimal-coupling wrapper now factors through support tightness of
  -- the chosen cost-realizing coupling, instead of reopening the transport-maximizer wrapper.
  exact existsExactTransportPotentialPair_of_costOptimalCoupling
    (htfin := htfin) (P := P) (Q := Q) πopt hπoptCost

/-- A strict finite transport-potential pair yields an anchored
`1`-Lipschitz witness with the same strict gap. -/
private theorem existsAnchoredPotential_gt_of_transportPotentialPair
    {t : Set E} (htfin : t.Finite) (a₀ : t) (P Q : ProbabilityMeasure t)
    {r : ℝ} {u v : t → ℝ}
    (hfeas : ∀ x y, u x + v y ≤ dist x y)
    (hgap :
      r < ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t)) :
    ∃ g : t → ℝ,
      g a₀ = 0 ∧
        LipschitzWith 1 g ∧
        r < ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t) := by
  classical
  -- Local instance justification (proof-local temporary data): finite-type integrability uses the Finite instance from htfin.
  letI : Finite t := htfin.to_subtype
  have hPIntU : Integrable u (P : Measure t) := MeasureTheory.Integrable.of_finite
  have hQIntV : Integrable v (Q : Measure t) := MeasureTheory.Integrable.of_finite
  have hfeasOne : ∀ x y, u x + v y ≤ (1 : ℝ) * dist x y := by
    intro x y
    simpa using hfeas x y
  obtain ⟨g, hgLip, hu_le, hv_le⟩ :=
    existsLipschitzPotential_of_transportInequalities
      (htfin := htfin) (α := 1) (hα := zero_le_one) hfeasOne
  have hgLipOne : LipschitzWith 1 g := by
    -- Proof comment: the finite transport-envelope helper already returns a `1`-Lipschitz
    -- potential once `α = 1`.
    simpa using hgLip
  have hPIntG : Integrable g (P : Measure t) := MeasureTheory.Integrable.of_finite
  have hQIntG : Integrable g (Q : Measure t) := MeasureTheory.Integrable.of_finite
  have hPmono :
      ∫ x, u x ∂(P : Measure t) ≤ ∫ x, g x ∂(P : Measure t) := by
    -- Proof comment: the envelope dominates the first transport potential pointwise, so the same
    -- order holds after integrating against `P`.
    refine MeasureTheory.integral_mono hPIntU hPIntG ?_
    intro x
    exact hu_le x
  have hQmono :
      ∫ y, v y ∂(Q : Measure t) ≤ ∫ y, -g y ∂(Q : Measure t) := by
    -- Proof comment: the envelope also bounds the second potential from above by `-g`.
    refine MeasureTheory.integral_mono hQIntV hQIntG.neg ?_
    intro y
    exact hv_le y
  have hQneg :
      ∫ y, -g y ∂(Q : Measure t) = -∫ y, g y ∂(Q : Measure t) := by
    -- Proof comment: rewrite the integrated upper bound into the signed dual difference.
    simpa using MeasureTheory.integral_neg (f := g) (μ := (Q : Measure t))
  have hgapG :
      r < ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t) := by
    -- Proof comment: combining the two monotonicity inequalities upgrades the strict pair gap to
    -- the single-potential dual gap.
    linarith
  obtain ⟨g₀, hg₀, hg₀Lip, hg₀Eq⟩ :=
    anchorShift_integralDifference_eq (htfin := htfin) a₀ P Q hgLipOne
  refine ⟨g₀, hg₀, hg₀Lip, ?_⟩
  -- Proof comment: subtracting the anchor value preserves the integral difference, so the
  -- anchored translate inherits the same strict inequality.
  rwa [hg₀Eq]

/-- Every feasible finite transport-potential pair is bounded above by
the finite Wasserstein value. -/
private theorem transportPotentialPair_objective_le_wassersteinDistance
    {t : Set E} (htfin : t.Finite) (P Q : ProbabilityMeasure t)
    {u v : t → ℝ} (hfeas : ∀ x y, u x + v y ≤ dist x y) :
    ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) ≤
      (wassersteinDistance P Q).toReal := by
  obtain ⟨πopt, hπoptCost⟩ := optimalFiniteCoupling_cost_eq_toReal (htfin := htfin) P Q
  -- Proof comment: evaluate weak duality on one coupling that already realizes the finite
  -- Wasserstein cost.
  calc
    ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) ≤
        ∫ z : t × t, dist z.1 z.2
          ∂((πopt.1 : ProbabilityMeasure (t × t)) : Measure (t × t)) := by
      exact transportPotentialPair_objective_le_couplingCost
        (htfin := htfin) (π := πopt) hfeas
    _ = (wassersteinDistance P Q).toReal := hπoptCost

/-- On a finite subtype, every strict lower real bound below
`wassersteinDistance P Q` admits a feasible finite transport-potential pair beating that bound. -/
private theorem existsFiniteTransportPotentialPair_gt_of_lt_distance
    {t : Set E} (htfin : t.Finite) (P Q : ProbabilityMeasure t) :
    ∀ r : ℝ, r < (wassersteinDistance P Q).toReal →
      ∃ u v : t → ℝ,
        (∀ x y, u x + v y ≤ dist x y) ∧
          r < ∫ x, u x ∂(P : Measure t) + ∫ y, v y ∂(Q : Measure t) := by
  intro r hr
  obtain ⟨u, v, hfeas, huvEq⟩ :=
    existsExactTransportPotentialPair_of_optimalFiniteCoupling
      (htfin := htfin) (P := P) (Q := Q)
  refine ⟨u, v, hfeas, ?_⟩
  -- Proof comment: the exact finite pair already realizes the Wasserstein value, so it beats
  -- every strict lower bound below that value.
  rw [← huvEq]
  exact hr

/-- On a finite metric subtype, the Wasserstein distance is bounded above by the supremum of the
signed integral difference over real-valued 1-Lipschitz tests vanishing at the anchor. -/
public theorem finiteSubtype_wassersteinDistance_le_dual
    {t : Set E} (htfin : t.Finite) (a₀ : t) (P Q : ProbabilityMeasure t) :
    wassersteinDistance P Q ≤
      ENNReal.ofReal
        (sSup {r : ℝ | ∃ g : t → ℝ,
          g a₀ = 0 ∧
            LipschitzWith 1 g ∧
            r = ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t)}) := by
  classical
  -- Local instance justification (proof-local temporary data): finite-type integrability uses the Finite instance from htfin.
  letI : Finite t := htfin.to_subtype
  let dualSet : Set ℝ :=
    {r : ℝ | ∃ g : t → ℝ,
      g a₀ = 0 ∧
        LipschitzWith 1 g ∧
        r = ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t)}
  have hdual_nonempty : dualSet.Nonempty := by
    exact ⟨0, zeroAnchoredPotential_mem_finiteDualSet a₀ P Q⟩
  have hdual_bdd : BddAbove dualSet := by
    refine ⟨(∫⁻ z : t × t, ENNReal.ofReal (dist z.1 z.2)
      ∂((P.prod Q : ProbabilityMeasure (t × t)) : Measure (t × t))).toReal, ?_⟩
    intro r hr
    rcases hr with ⟨g, hg₀, hgLip, rfl⟩
    -- Proof comment: weak duality against the product coupling gives a concrete uniform upper
    -- bound for every anchored finite witness.
    exact lipschitzIntegralDifference_le_couplingCost
      (x₀ := a₀) (P := P) (Q := Q) (π := P.prod Q) (isCoupling_prod P Q) hg₀ hgLip
      MeasureTheory.Integrable.of_finite MeasureTheory.Integrable.of_finite
  have hdual_nonneg : 0 ≤ sSup dualSet := by
    -- Proof comment: the anchored zero witness shows that the finite dual supremum is at least
    -- `0`, so comparing `ENNReal.ofReal` values reduces to comparing real numbers.
    exact le_csSup hdual_bdd (zeroAnchoredPotential_mem_finiteDualSet a₀ P Q)
  have hW_ne_top : wassersteinDistance P Q ≠ ∞ := by
    exact (ne_of_lt (finiteSubtype_wassersteinDistance_lt_top htfin P Q))
  have hleSup :
      (wassersteinDistance P Q).toReal ≤ sSup dualSet := by
    refine le_of_forall_lt ?_
    intro r hr
    obtain ⟨g, hg₀, hgLip, hgap⟩ :=
      existsAnchoredPotential_gt_of_lt_wassersteinDistance
        (htfin := htfin) (a₀ := a₀) (P := P) (Q := Q) r hr
    have hmem :
        ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t) ∈ dualSet := by
      exact ⟨g, hg₀, hgLip, rfl⟩
    -- Proof comment: every strict lower real bound is exceeded by some dual-set element, so the
    -- dual supremum dominates the finite Wasserstein value.
    exact lt_csSup_of_lt hdual_bdd hmem hgap
  -- Proof comment: the finite Wasserstein value is finite, so the real comparison upgrades back
  -- to the desired `ENNReal` inequality.
  exact (ENNReal.le_ofReal_iff_toReal_le hW_ne_top hdual_nonneg).2 hleSup

/-- On a finite subtype, the anchored finite dual problem admits an
exact maximizer realizing `(wassersteinDistance P Q).toReal`. -/
public theorem existsExactAnchoredPotential_eq_wassersteinDistance
    {t : Set E} (htfin : t.Finite) (a₀ : t) (P Q : ProbabilityMeasure t) :
    ∃ g : t → ℝ,
      g a₀ = 0 ∧
        LipschitzWith 1 g ∧
        (wassersteinDistance P Q).toReal =
          ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t) := by
  -- Local instance justification (proof-local temporary data): finite-type integrability requires a Finite instance built from htfin.
  letI : Finite t := htfin.to_subtype
  -- Route correction: after isolating the strict reverse inequality at the dual-supremum level,
  -- the exact theorem only has to compare the compactness maximizer against that supremum.
  obtain ⟨g, hg₀, hgLip, hgmax⟩ :=
    existsMaximizingAnchoredPotential (htfin := htfin) (a₀ := a₀) P Q
  let dualSet : Set ℝ :=
    {r : ℝ | ∃ h : t → ℝ,
      h a₀ = 0 ∧
        LipschitzWith 1 h ∧
        r = ∫ x, h x ∂(P : Measure t) - ∫ x, h x ∂(Q : Measure t)}
  have hdual_nonempty : dualSet.Nonempty := by
    exact ⟨0, zeroAnchoredPotential_mem_finiteDualSet a₀ P Q⟩
  have hdual_nonneg : 0 ≤ sSup dualSet := by
    exact le_csSup
      (by
        refine ⟨(∫⁻ z : t × t, ENNReal.ofReal (dist z.1 z.2)
          ∂((P.prod Q : ProbabilityMeasure (t × t)) : Measure (t × t))).toReal, ?_⟩
        intro r hr
        rcases hr with ⟨h, hh₀, hhLip, rfl⟩
        exact lipschitzIntegralDifference_le_couplingCost
          (x₀ := a₀) (P := P) (Q := Q) (π := P.prod Q) (isCoupling_prod P Q) hh₀ hhLip
          MeasureTheory.Integrable.of_finite MeasureTheory.Integrable.of_finite)
      (zeroAnchoredPotential_mem_finiteDualSet a₀ P Q)
  have hW_ne_top : wassersteinDistance P Q ≠ ∞ := by
    exact (ne_of_lt (finiteSubtype_wassersteinDistance_lt_top htfin P Q))
  have hupper :
      ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t) ≤
        (wassersteinDistance P Q).toReal :=
    anchoredPotential_objective_le_wassersteinDistance
      (htfin := htfin) (a₀ := a₀) P Q hg₀ hgLip
  have hsSup_le :
      sSup dualSet ≤
        ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t) := by
    refine csSup_le hdual_nonempty ?_
    intro r hr
    rcases hr with ⟨h, hh₀, hhLip, rfl⟩
    -- Proof comment: the compactness maximizer dominates every anchored feasible witness, so it
    -- also dominates the whole dual supremum.
    exact hgmax h hh₀ hhLip
  have hlower :
      (wassersteinDistance P Q).toReal ≤
        ∫ x, g x ∂(P : Measure t) - ∫ x, g x ∂(Q : Measure t) := by
    have hW_le_dual :
        wassersteinDistance P Q ≤ ENNReal.ofReal (sSup dualSet) := by
      simpa [dualSet] using
        finiteSubtype_wassersteinDistance_le_dual
          (htfin := htfin) (a₀ := a₀) (P := P) (Q := Q)
    have hW_le_sSup :
        (wassersteinDistance P Q).toReal ≤ sSup dualSet :=
      (ENNReal.le_ofReal_iff_toReal_le hW_ne_top hdual_nonneg).1 hW_le_dual
    -- Proof comment: the standalone dual-sup lower bound and the maximality of `g` now combine
    -- to give the exact reverse inequality for the compactness-selected witness.
    exact le_trans hW_le_sSup hsSup_le
  refine ⟨g, hg₀, hgLip, ?_⟩
  exact le_antisymm hlower hupper

end ProbabilityTheory
