/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.Lp.Gauge
public import ReasLib.Analysis.Analytic.SignPresentation
public import ReasLib.Analysis.Analytic.MonomialNormalization
public import ReasLib.Analysis.KurdykaLojasiewicz.MonomialLevel
public import ReasLib.Topology.Semicontinuity.WithTop
public import ReasLib.Set.Indicator
public import ReasLib.Topology.Compact.RealValued
public import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Euclidean
public import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Operations
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Kurdyka–Łojasiewicz inequalities for ℓᵖ penalties and constraints

For positive irrational `p`, objectives built from lower semicontinuous
semialgebraic terms and a nonnegative weighted ℓᵖ gauge penalty admit
power desingularizers wherever the limiting subdifferential is nonempty.
The same result holds for a closed ℓᵖ ball constraint on one block, or for
ball constraints on both blocks with coordinatewise nonnegativity on the
second block.

The proof uses local sign descriptions of the finite objective graph in
coordinate magnitudes and their powers. Monomial charts on the positive
gap region yield the level-wise subgradient bounds.
-/

public section

open scoped BigOperators Topology

open GeneralizedSemianalytic KurdykaLojasiewicz

/-- The isometric two-block Euclidean chart restricts the
input tuple to the two summands. -/
private lemma euclideanSumChart_ofLp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : Sum ι κ → ℝ) :
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Sum ι κ ↦ ℝ) (WithLp.toLp 2 x)).ofLp =
      (WithLp.toLp 2 (x ∘ Sum.inl), WithLp.toLp 2 (x ∘ Sum.inr)) := by
  -- The chart is the block restriction followed by the Euclidean wrappers.
  rfl

/-- Forgetting the Euclidean norm on the product gives the
same two blocks as the continuous linear sum chart. -/
private lemma euclideanSumChart_eq_sumEquivProd {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : Sum ι κ → ℝ) :
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Sum ι κ ↦ ℝ) (WithLp.toLp 2 x)).ofLp =
      EuclideanSpace.sumEquivProd (WithLp.toLp 2 x) := by
  -- The continuous linear chart is defined by forgetting the product wrapper.
  rfl

/-- Adding an indicator restricts the finite graph to the indicated set. -/
private lemma addIndicator_eq_coe_iff {E : Type*} {S : Set E} {x : E} {u : WithTop ℝ} {r : ℝ} :
    u + S.indicatorTop x = (r : WithTop ℝ) ↔ x ∈ S ∧ u = (r : WithTop ℝ) := by
  -- Only the zero branch of the indicator can give a finite value.
  by_cases hx : x ∈ S
  · simp only [Set.indicatorTop_of_mem _ _ hx, add_zero, hx, true_and]
  · simp only [Set.indicatorTop_of_notMem _ _ hx, WithTop.add_top, WithTop.top_ne_coe, hx,
      false_and]

/-- The finite values of an affine penalty sum split into the
two objective values and the real penalty. -/
private lemma addPenalty_eq_coe_iff {u v : WithTop ℝ} {c r : ℝ} :
    u + (c : WithTop ℝ) + v = (r : WithTop ℝ) ↔
      ∃ a b : ℝ, u = ↑a ∧ v = ↑b ∧ r = a + c + b := by
  constructor
  · intro h
    obtain ⟨d, b, hd, hb, hr⟩ := WithTop.add_eq_coe.mp h
    obtain ⟨a, c', ha, hc, hd'⟩ := WithTop.add_eq_coe.mp hd.symm
    have hc' := WithTop.coe_eq_coe.mp hc
    exact ⟨a, b, ha.symm, hb.symm, hr.symm.trans (congrArg (· + b) (hd'.symm.trans
      (congrArg (a + ·) hc')))⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    rw [ha, hb, ← WithTop.coe_add, ← WithTop.coe_add]

/-- Finite values of a lower semicontinuous extended-real
function have a common real lower bound on a compact set. -/
private lemma existsRealLowerBoundOnCompact {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {f : X → WithTop ℝ} (hf : LowerSemicontinuousOn f K) :
    ∃ lower : ℝ, ∀ z ∈ K, ∀ r : ℝ, f z = ↑r → lower ≤ r := by
  -- An extended-real lower bound is either finite or excludes every finite value.
  obtain ⟨bound, hb⟩ := hf.bddBelow_of_isCompact hK
  by_cases hTop : bound = ⊤
  · refine ⟨0, fun z hz r hr ↦ ?_⟩
    have h := hb (Set.mem_image_of_mem f hz)
    rw [hTop, hr] at h
    exact (WithTop.not_top_le_coe r h).elim
  · obtain ⟨lower, rfl⟩ := WithTop.ne_top_iff_exists.mp hTop
    refine ⟨lower, fun z hz r hr ↦ ?_⟩
    have h := hb (Set.mem_image_of_mem f hz)
    rwa [hr, WithTop.coe_le_coe] at h

/-- A finite level of two lower semicontinuous summands and
a nonnegative real penalty has a bounded lift by the two finite summand values.
The restriction does not need to be closed. -/
private lemma existsBoundedLevelLift {X : Type*} [MetricSpace X] {K S : Set X}
    (hK : IsCompact K) {f H : X → WithTop ℝ} (hf : LowerSemicontinuousOn f K)
    (hH : LowerSemicontinuousOn H K) {penalty : X → ℝ} (hPenalty : ∀ z ∈ K, 0 ≤ penalty z)
    (base : ℝ) :
    ∃ lowerF lowerH : ℝ,
      let lift := {w : (X × ℝ) × ℝ × ℝ | w.1.1 ∈ K ∩ S ∧ w.1.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
        f w.1.1 = ↑w.2.1 ∧ H w.1.1 = ↑w.2.2 ∧ base + w.1.2 = w.2.1 + penalty w.1.1 + w.2.2 ∧
        lowerF ≤ w.2.1 ∧ lowerH ≤ w.2.2}
      IsCompact (closure lift) ∧ Prod.fst '' lift = {w : X × ℝ | w.1 ∈ K ∩ S ∧
        w.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ f w.1 + (penalty w.1 : WithTop ℝ) + H w.1 = ↑(base + w.2)} := by
  obtain ⟨lowerF, hLowerF⟩ := existsRealLowerBoundOnCompact hK hf
  obtain ⟨lowerH, hLowerH⟩ := existsRealLowerBoundOnCompact hK hH
  refine ⟨lowerF, lowerH, ?_⟩
  dsimp only
  constructor
  · -- The total level and the other summand's lower bound give each upper bound.
    have hBox := (hK.prod (isCompact_Icc (α := ℝ) (a := 0) (b := 1))).prod
      ((isCompact_Icc (a := lowerF) (b := base + 1 - lowerH)).prod
        (isCompact_Icc (a := lowerH) (b := base + 1 - lowerF)))
    refine hBox.of_isClosed_subset isClosed_closure (closure_minimal ?_ hBox.isClosed)
    rintro ⟨⟨z, t⟩, a, b⟩ ⟨hz, ht, hza, hzb, hLevel, ha, hb⟩
    exact ⟨⟨hz.1, ht.1.le, ht.2.le⟩, ⟨ha, by linarith [hPenalty z hz.1, ht.2]⟩,
      ⟨hb, by linarith [hPenalty z hz.1, ht.2]⟩⟩
  · -- A finite sum can be split into its real summands, and conversely recombined.
    ext w
    rcases w with ⟨z, t⟩
    constructor
    · rintro ⟨⟨point, a, b⟩, hLift, hPoint⟩
      have hPoint' : point = (z, t) := hPoint
      subst point
      obtain ⟨hz, ht, hza, hzb, hLevel, _, _⟩ := hLift
      refine ⟨hz, ht, ?_⟩
      rw [hza, hzb, ← WithTop.coe_add, ← WithTop.coe_add, hLevel]
    · rintro ⟨hz, ht, hValue⟩
      obtain ⟨r, b, hr, hb, hLevel⟩ := WithTop.add_eq_coe.mp hValue
      obtain ⟨a, c, ha, hc, hSum⟩ := WithTop.add_eq_coe.mp hr.symm
      have hc' := WithTop.coe_eq_coe.mp hc
      refine ⟨((z, t), a, b), ⟨hz, ht, ha.symm, hb.symm, ?_,
        hLowerF z hz.1 a ha.symm, hLowerH z hz.1 b hb.symm⟩, rfl⟩
      rw [← hLevel, ← hSum, hc']

/-- The nonnegative output of the ℓᵖ gauge is recovered
from the individual power witnesses by a single positive power equation. -/
private lemma gaugePowerWitness_iff {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p)
    {x q : ι → ℝ} {w : ℝ} (hw : 0 ≤ w) (hq : ∀ i, q i = |x i| ^ p) :
    w ^ p = ∑ i, q i ↔ w = (∑ i, |x i| ^ p) ^ (1 / p) := by
  -- Invert the power on the nonnegative half-line, including at zero.
  have hs : 0 ≤ ∑ i, |x i| ^ p := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  simp only [hq, one_div]
  constructor
  · intro hh
    rw [← hh, Real.rpow_rpow_inv hw hp.ne']
  · intro hh
    rw [hh, Real.rpow_inv_rpow hs hp.ne']

/-- Adjoining the individual power witnesses and the
nonnegative gauge value preserves compact closure and projects onto the full
original domain. The defining tests use only guarded coordinate powers. -/
private lemma compactClosureGaugeLift {X ι : Type*} [TopologicalSpace X] [T2Space X] [Fintype ι]
    {S : Set X} (hS : IsCompact (closure S)) {z : X → ι → ℝ} (hz : Continuous z)
    {p : ℝ} (hp : 0 < p) :
    let lift := {w : X × (ι → ℝ) × ℝ | w.1 ∈ S ∧ (∀ i, w.2.1 i = |z w.1 i| ^ p) ∧
      0 ≤ w.2.2 ∧ w.2.2 ^ p = ∑ i, w.2.1 i}
    IsCompact (closure lift) ∧ Prod.fst '' lift = S := by
  let powers := fun x : X ↦ fun i ↦ |z x i| ^ p
  let gauge := fun x : X ↦ (∑ i, powers x i) ^ (1 / p)
  let liftMap := fun x : X ↦ (x, powers x, gauge x)
  have hPowers : Continuous powers := continuous_pi fun i ↦
    ((continuous_apply i).comp hz).abs.rpow_const (fun _ ↦ Or.inr hp.le)
  have hGauge : Continuous gauge :=
    (continuous_finsetSum _ (fun i _ ↦ (continuous_apply i).comp hPowers)).rpow_const
      (fun _ ↦ Or.inr (div_nonneg zero_le_one hp.le))
  have hNonneg (x : X) : 0 ≤ gauge x := Real.rpow_nonneg
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  -- The power equations describe the graph of a continuous map, not just a subset of it.
  dsimp only
  have hEq : {w : X × (ι → ℝ) × ℝ | w.1 ∈ S ∧ (∀ i, w.2.1 i = |z w.1 i| ^ p) ∧
      0 ≤ w.2.2 ∧ w.2.2 ^ p = ∑ i, w.2.1 i} = liftMap '' S := by
    ext w
    rcases w with ⟨x, q, v⟩
    constructor
    · rintro ⟨hx, hq, hv, hSum⟩
      have hq' : q = powers x := funext hq
      have hv' : v = gauge x := (gaugePowerWitness_iff hp hv hq).mp hSum
      exact ⟨x, hx, Prod.ext rfl (Prod.ext hq'.symm hv'.symm)⟩
    · rintro ⟨y, hy, hEq⟩
      have hx : y = x := congrArg Prod.fst hEq
      subst y
      have hq := (congrArg (fun w : X × (ι → ℝ) × ℝ ↦ w.2.1) hEq).symm
      have hv := (congrArg (fun w : X × (ι → ℝ) × ℝ ↦ w.2.2) hEq).symm
      dsimp [liftMap] at hq hv
      subst q
      subst v
      exact ⟨hy, fun _ ↦ rfl, hNonneg x,
        (gaugePowerWitness_iff hp (hNonneg x) (fun _ ↦ rfl)).mpr rfl⟩
  rw [hEq]
  have hCompact := hS.image (continuous_id.prodMk (hPowers.prodMk hGauge) : Continuous liftMap)
  refine ⟨hCompact.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.image_mono subset_closure) hCompact.isClosed), ?_⟩
  -- The first coordinate of the lift is the original point.
  rw [Set.image_image]
  exact Set.image_id S

/-- Primal coordinates and gap, followed by the two
finite summand values and the two nonnegative gauge values. -/
private abbrev GaugeLevelPoint (ι : Type*) := ((ι → ℝ) × ℝ) × ℝ × ℝ × ℝ × ℝ

/-- The positive-level coordinate of a lifted level point. -/
private def gaugeLevelGap {ι : Type*} : GaugeLevelPoint ι → ℝ := fun w ↦ w.1.2

/-- Positive levels cut out by two finite graphs, guarded
power equations, and affine bounds and equalities. -/
private def guardedGaugeLevels {ι κ ν : Type*} [Fintype κ] [Fintype ν]
    (l : κ → ι) (r : ν → ι) (p weight base : ℝ) (L R : WithTop ℝ) (J : Finset ι)
    (f H : (ι → ℝ) → WithTop ℝ) : Set (GaugeLevelPoint ι) :=
  {w | let x := w.1.1; let a := w.2.1; let b := w.2.2.1
       let u := w.2.2.2.1; let v := w.2.2.2.2
       f x = ↑a ∧ H x = ↑b ∧ base + gaugeLevelGap w = a + weight * v + b ∧
       0 ≤ u ∧ u ^ p = ∑ i, |x (l i)| ^ p ∧
       0 ≤ v ∧ v ^ p = ∑ i, |x (r i)| ^ p ∧
       (↑u : WithTop ℝ) ≤ L ∧ (↑v : WithTop ℝ) ≤ R ∧
       (∀ i ∈ J, 0 ≤ x i) ∧ 0 < gaugeLevelGap w}

/-- The power equations identify the two gauge values. -/
private lemma mem_guardedGaugeLevels_iff {ι κ ν : Type*} [Fintype κ] [Fintype ν]
    {l : κ → ι} {r : ν → ι} {p : ℝ} (hp : 0 < p) {weight base : ℝ}
    {L R : WithTop ℝ} {J : Finset ι} {f H : (ι → ℝ) → WithTop ℝ}
    {x : ι → ℝ} {t a b u v : ℝ} :
    ((x, t), a, b, u, v) ∈ guardedGaugeLevels l r p weight base L R J f H ↔
    u = PiLp.coordinateGauge l p x ∧ v = PiLp.coordinateGauge r p x ∧
      f x = ↑a ∧ H x = ↑b ∧ base + t = a + weight * v + b ∧
      (↑u : WithTop ℝ) ≤ L ∧ (↑v : WithTop ℝ) ≤ R ∧ (∀ i ∈ J, 0 ≤ x i) ∧ 0 < t := by
  -- Invert each power using its nonnegative output guard.
  constructor
  · rintro ⟨ha, hb, hGap, hu, huPow, hv, hvPow, hL, hR, hJ, ht⟩
    exact ⟨(gaugePowerWitness_iff hp hu (fun _ ↦ rfl)).mp huPow,
      (gaugePowerWitness_iff hp hv (fun _ ↦ rfl)).mp hvPow, ha, hb, hGap, hL, hR, hJ, ht⟩
  · rintro ⟨rfl, rfl, ha, hb, hGap, hL, hR, hJ, ht⟩
    exact ⟨ha, hb, hGap, PiLp.coordinateGauge_nonneg ..,
      (gaugePowerWitness_iff hp (PiLp.coordinateGauge_nonneg l p x) (fun _ ↦ rfl)).mpr rfl,
      PiLp.coordinateGauge_nonneg ..,
      (gaugePowerWitness_iff hp (PiLp.coordinateGauge_nonneg r p x) (fun _ ↦ rfl)).mpr rfl,
      hL, hR, hJ, ht⟩

/-- The guarded levels over a compact primal set admit a
lift with compact closure covering every positive finite level below `1`. -/
private lemma existsCompactGuardedLevelLift {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    {l : κ → ι} {r : ν → ι} {p weight base : ℝ} (hp : 0 < p) (hw : 0 ≤ weight)
    {L R : WithTop ℝ} {J : Finset ι} {f H : (ι → ℝ) → WithTop ℝ}
    {K : Set (ι → ℝ)} (hK : IsCompact K) (hf : LowerSemicontinuousOn f K)
    (hH : LowerSemicontinuousOn H K) :
    ∃ T : Set (GaugeLevelPoint ι), IsCompact (closure T) ∧
      T ⊆ guardedGaugeLevels l r p weight base L R J f H ∧
      ∀ x ∈ K, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (↑(PiLp.coordinateGauge l p x) : WithTop ℝ) ≤ L →
        (↑(PiLp.coordinateGauge r p x) : WithTop ℝ) ≤ R → (∀ i ∈ J, 0 ≤ x i) →
        f x + (↑(weight * PiLp.coordinateGauge r p x) : WithTop ℝ) + H x = ↑(base + t) →
        ∃ w ∈ T, w.1 = (x, t) := by
  let S : Set (ι → ℝ) := {x | (↑(PiLp.coordinateGauge l p x) : WithTop ℝ) ≤ L ∧
    (↑(PiLp.coordinateGauge r p x) : WithTop ℝ) ≤ R ∧ (∀ i ∈ J, 0 ≤ x i)}
  obtain ⟨lowerF, lowerH, hCompact, hProject⟩ := existsBoundedLevelLift (S := S) hK hf hH
    (penalty := fun x ↦ weight * PiLp.coordinateGauge r p x)
    (fun x _ ↦ mul_nonneg hw (PiLp.coordinateGauge_nonneg r p x)) base
  let bounded := {w : ((ι → ℝ) × ℝ) × ℝ × ℝ | w.1.1 ∈ K ∩ S ∧
    w.1.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ f w.1.1 = ↑w.2.1 ∧ H w.1.1 = ↑w.2.2 ∧
    base + w.1.2 = w.2.1 + weight * PiLp.coordinateGauge r p w.1.1 + w.2.2 ∧
    lowerF ≤ w.2.1 ∧ lowerH ≤ w.2.2}
  -- Append both continuous gauge values to the bounded summand lift.
  let appendGauges : ((ι → ℝ) × ℝ) × ℝ × ℝ → GaugeLevelPoint ι :=
    fun w ↦ (w.1, w.2.1, w.2.2, PiLp.coordinateGauge l p w.1.1, PiLp.coordinateGauge r p w.1.1)
  have hPrimal : Continuous (fun w : ((ι → ℝ) × ℝ) × ℝ × ℝ ↦ w.1.1) :=
    continuous_fst.comp continuous_fst
  have hAppend : Continuous appendGauges := continuous_fst.prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).prodMk
        (((PiLp.continuous_coordinateGauge l hp).comp hPrimal).prodMk
          ((PiLp.continuous_coordinateGauge r hp).comp hPrimal))))
  refine ⟨appendGauges '' bounded, ?_, ?_, ?_⟩
  · have hBox := hCompact.image hAppend
    exact hBox.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.image_mono subset_closure) hBox.isClosed)
  · rintro _ ⟨⟨⟨x, t⟩, a, b⟩, ⟨hx, ht, ha, hb, hGap, _, _⟩, rfl⟩
    exact (mem_guardedGaugeLevels_iff hp).mpr
      ⟨rfl, rfl, ha, hb, hGap, hx.2.1, hx.2.2.1, hx.2.2.2, ht.1⟩
  · intro x hx t ht hL hR hJ hLevel
    have hMem : (x, t) ∈ Prod.fst '' bounded := by
      change (x, t) ∈ Prod.fst '' _
      rw [hProject]
      exact ⟨⟨hx, hL, hR, hJ⟩, ht, hLevel⟩
    obtain ⟨w, hw, hPoint⟩ := hMem
    exact ⟨appendGauges w, ⟨w, hw, rfl⟩, hPoint⟩

/-- Local finite chart covers at the zero fiber give a
finite cover on a uniform positive-level window inside a compact enclosure. -/
private lemma existsFiniteChartsNearZero {X C : Type*} [TopologicalSpace X] {K T : Set X}
    (hK : IsCompact K) (hTK : T ⊆ K) {gap : X → ℝ} (hGap : Continuous gap)
    (image : C → Set X)
    (hLocal : ∀ w ∈ K, gap w = 0 → ∃ U : Set X, IsOpen U ∧ w ∈ U ∧
      ∃ cs : Finset C, ∀ y ∈ T ∩ U, ∃ c ∈ cs, y ∈ image c) :
    ∃ cs : Finset C, ∃ η : ℝ, 0 < η ∧ ∀ y ∈ T, |gap y| < η → ∃ c ∈ cs, y ∈ image c := by
  classical
  let Z := K ∩ {w | gap w = 0}
  have hAt (w : Z) := hLocal w w.2.1 w.2.2
  choose U hOpen hMem cs hCover using hAt
  obtain ⟨I, η, hη, hNear⟩ := hK.exists_small_level_cover hGap hOpen
    (fun w hw hZero ↦ ⟨⟨w, hw, hZero⟩, hMem ⟨w, hw, hZero⟩⟩)
  refine ⟨I.biUnion cs, η, hη, fun y hy hSmall ↦ ?_⟩
  obtain ⟨i, hi, hyU⟩ := hNear y (hTK hy) hSmall
  obtain ⟨c, hc, hImage⟩ := hCover i y ⟨hy, hyU⟩
  exact ⟨c, Finset.mem_biUnion.mpr ⟨i, hi, hc⟩, hImage⟩

/-- Pulling a finite semialgebraic graph back by analytic
coordinates gives an analytic sign presentation. -/
private lemma analyticSignPresentationOfFiniteGraph {E I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite I] {center : E} {f : (I → ℝ) → WithTop ℝ}
    (hf : Function.isSemialgebraic f) {val : Option I → E → ℝ}
    (hv : ∀ i, AnalyticAt ℝ (val i) center) :
    HasAnalyticSignPresentationAt center (fun x ↦ f (fun i ↦ val (some i) x) = ↑(val none x)) := by
  obtain ⟨m, n, eqPoly, ltPoly, hTests⟩ :=
    Set.isSemialgebraic_iff.mp (Function.isSemialgebraic_iff.mp hf)
  -- Each graph piece is a finite conjunction, and the graph is their finite union.
  have hPair (j : Fin m) (k : Fin n) : HasAnalyticSignPresentationAt center
      (fun x ↦ MvPolynomial.eval (fun i ↦ val i x) (eqPoly j k) = 0 ∧
        MvPolynomial.eval (fun i ↦ val i x) (ltPoly j k) < 0) := by
    simpa only [sign_eq_zero_iff, sign_eq_neg_one_iff] using
      ((HasAnalyticSignPresentationAt.single (analyticAtEvalOfAnalytic hv (eqPoly j k)) (· = 0)).and
        (HasAnalyticSignPresentationAt.single (analyticAtEvalOfAnalytic hv (ltPoly j k)) (· = -1)))
  have hPiece (j : Fin m) := HasAnalyticSignPresentationAt.combine (hPair j) (fun T ↦ ∀ k, T k)
  have hGraph (x : E) : f (fun i ↦ val (some i) x) = ↑(val none x) ↔ _ :=
    Function.mem_finiteGraph.symm.trans (hTests (fun i ↦ val i x))
  simp_rw [hGraph]
  exact HasAnalyticSignPresentationAt.combine hPiece (fun T ↦ ∃ j, T j)

/-- A possibly infinite upper bound on an analytic function
has an analytic sign presentation. -/
private lemma analyticSignPresentationOfUpperBound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {center : E} {g : E → ℝ} (hg : AnalyticAt ℝ g center) (bound : WithTop ℝ) :
    HasAnalyticSignPresentationAt center (fun x ↦ (g x : WithTop ℝ) ≤ bound) := by
  -- The infinite bound contributes no test; a finite bound contributes an affine test.
  cases bound using WithTop.recTopCoe with
  | top =>
    refine ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, ?_⟩
    intro _ _ _
    exact iff_of_true le_top le_top
  | coe bound =>
    simpa only [WithTop.coe_le_coe, sign_nonneg_iff, Pi.sub_apply, sub_nonneg] using
      HasAnalyticSignPresentationAt.single ((analyticAt_const (v := bound)).sub hg) (0 ≤ ·)

/-- Independent real coordinates for the powers of the
primal coordinates and of the two gauges. -/
private abbrev GaugePowerPoint (ι : Type*) := (ι → ℝ) × ℝ × ℝ

/-- The guarded level conditions with the powers represented
by independent coordinates. -/
private def guardedLevelTests {ι κ ν : Type*} [Fintype κ] [Fintype ν]
    (l : κ → ι) (r : ν → ι) (weight base : ℝ) (L R : WithTop ℝ) (J : Finset ι)
    (f H : (ι → ℝ) → WithTop ℝ) (z : GaugeLevelPoint ι × GaugePowerPoint ι) : Prop :=
  f z.1.1.1 = ↑z.1.2.1 ∧ H z.1.1.1 = ↑z.1.2.2.1 ∧
    base + gaugeLevelGap z.1 = z.1.2.1 + weight * z.1.2.2.2.2 + z.1.2.2.1 ∧
    0 ≤ z.1.2.2.2.1 ∧ z.2.2.1 = ∑ i, z.2.1 (l i) ∧
    0 ≤ z.1.2.2.2.2 ∧ z.2.2.2 = ∑ i, z.2.1 (r i) ∧
    (↑z.1.2.2.2.1 : WithTop ℝ) ≤ L ∧ (↑z.1.2.2.2.2 : WithTop ℝ) ≤ R ∧
    (∀ i ∈ J, 0 ≤ z.1.1.1 i) ∧ 0 < gaugeLevelGap z.1

/-- Substituting absolute powers in the independent power
coordinates recovers the guarded level predicate, including its zero faces. -/
private lemma guardedLevelTests_absPower_iff {ι κ ν : Type*} [Fintype κ] [Fintype ν]
    (l : κ → ι) (r : ν → ι) (p weight base : ℝ) (L R : WithTop ℝ) (J : Finset ι)
    (f H : (ι → ℝ) → WithTop ℝ) (w : GaugeLevelPoint ι) :
    guardedLevelTests l r weight base L R J f H
      (w, (fun i ↦ |w.1.1 i| ^ p), |w.2.2.2.1| ^ p, |w.2.2.2.2| ^ p) ↔
    w ∈ guardedGaugeLevels l r p weight base L R J f H := by
  -- The nonnegativity guards allow removing the added absolute values.
  simp only [guardedLevelTests, guardedGaugeLevels, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ha, hb, ht, hu, huPow, hv, hvPow, hL, hR, hJ, hGap⟩
    exact ⟨ha, hb, ht, hu, abs_of_nonneg hu ▸ huPow, hv, abs_of_nonneg hv ▸ hvPow, hL, hR, hJ, hGap⟩
  · rintro ⟨ha, hb, ht, hu, huPow, hv, hvPow, hL, hR, hJ, hGap⟩
    exact ⟨ha, hb, ht, hu, (abs_of_nonneg hu).symm ▸ huPow, hv,
      (abs_of_nonneg hv).symm ▸ hvPow, hL, hR, hJ, hGap⟩

/-- With independent power coordinates, every guarded level
condition is determined by finitely many analytic signs. -/
private lemma guardedLevelTests_hasAnalyticSigns {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (l : κ → ι) (r : ν → ι) (weight base : ℝ) (L R : WithTop ℝ) (J : Finset ι)
    {f H : (ι → ℝ) → WithTop ℝ} (hf : Function.isSemialgebraic f) (hH : Function.isSemialgebraic H)
    (center : GaugeLevelPoint ι × GaugePowerPoint ι) :
    HasAnalyticSignPresentationAt center (guardedLevelTests l r weight base L R J f H) := by
  -- The finite graph tests and all remaining constraints use only analytic projections.
  let E := GaugeLevelPoint ι × GaugePowerPoint ι
  let x (i : ι) (z : E) := z.1.1.1 i
  let a (z : E) := z.1.2.1
  let b (z : E) := z.1.2.2.1
  let u (z : E) := z.1.2.2.2.1
  let v (z : E) := z.1.2.2.2.2
  let t (z : E) := gaugeLevelGap z.1
  let pow (i : ι) (z : E) := z.2.1 i
  let upow (z : E) := z.2.2.1
  let vpow (z : E) := z.2.2.2
  have hx (i : ι) : AnalyticAt ℝ (x i) center :=
    ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt _).comp
      (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst))
  have ha : AnalyticAt ℝ a center := analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
  have hb : AnalyticAt ℝ b center :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))
  have huv : AnalyticAt ℝ (fun z : E ↦ z.1.2.2.2) center :=
    analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))
  have hu : AnalyticAt ℝ u center := analyticAt_fst.comp huv
  have hv : AnalyticAt ℝ v center := analyticAt_snd.comp huv
  have ht : AnalyticAt ℝ t center := analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  have hp (i : ι) : AnalyticAt ℝ (pow i) center :=
    ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt _).comp
      (analyticAt_fst.comp analyticAt_snd)
  have hup : AnalyticAt ℝ upow center := analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have hvp : AnalyticAt ℝ vpow center := analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  have graph (g : (ι → ℝ) → WithTop ℝ) (hg : Function.isSemialgebraic g) {value : E → ℝ}
      (hvalue : AnalyticAt ℝ value center) :
      HasAnalyticSignPresentationAt center (fun z ↦ g (fun i ↦ x i z) = ↑(value z)) :=
    analyticSignPresentationOfFiniteGraph hg (val := Option.elim' value x)
      (Option.rec hvalue hx)
  have nonneg {q : E → ℝ} (hq : AnalyticAt ℝ q center) :
      HasAnalyticSignPresentationAt center (fun z ↦ 0 ≤ q z) := by
    simpa only [sign_nonneg_iff] using HasAnalyticSignPresentationAt.single hq (0 ≤ ·)
  have eqTest {g h : E → ℝ} (hg : AnalyticAt ℝ g center) (hh : AnalyticAt ℝ h center) :
      HasAnalyticSignPresentationAt center (fun z ↦ g z = h z) := by
    simpa only [sign_eq_zero_iff, Pi.sub_apply, sub_eq_zero] using
      HasAnalyticSignPresentationAt.single (hg.sub hh) (· = 0)
  have hGap := eqTest ((analyticAt_const (v := base)).add ht)
    ((ha.add ((analyticAt_const (v := weight)).mul hv)).add hb)
  have hLeft := eqTest hup (Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ hp (l i))
  have hRight := eqTest hvp (Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ hp (r i))
  have hJ := HasAnalyticSignPresentationAt.combine (I := J) (fun i ↦ nonneg (hx i.1))
    (fun T ↦ ∀ i, T i)
  have hPrimal : HasAnalyticSignPresentationAt center (fun z ↦ ∀ i ∈ J, 0 ≤ x i z) := by
    simpa only [Subtype.forall] using hJ
  have hPos : HasAnalyticSignPresentationAt center (fun z ↦ 0 < t z) := by
    simpa only [sign_eq_one_iff] using HasAnalyticSignPresentationAt.single ht (· = 1)
  -- Conjoin the graph, level, power, and domain tests without changing any signs.
  exact (graph f hf ha).and ((graph H hH hb).and (hGap.and ((nonneg hu).and (hLeft.and
    ((nonneg hv).and (hRight.and ((analyticSignPresentationOfUpperBound hu L).and
      ((analyticSignPresentationOfUpperBound hv R).and (hPrimal.and hPos)))))))))

/-- A translated absolute power uses an independent power
coordinate at a zero center and is an ordinary function of the shift otherwise. -/
private noncomputable def recenteredAbsPower (p center : ℝ) (z : ℝ × ℝ) : ℝ :=
  if center = 0 then z.2 else |center + z.1| ^ p

/-- The recentered absolute power model realizes the
translated power upon substituting the power coordinate. -/
private lemma recenteredAbsPower_apply (p center shift : ℝ) :
    recenteredAbsPower p center (shift, |shift| ^ p) = |center + shift| ^ p := by
  -- At center zero the independent coordinate supplies the power exactly.
  by_cases h : center = 0
  · simp only [recenteredAbsPower, h, zero_add, ite_true]
  · simp only [recenteredAbsPower, h, ite_false]

/-- The absolute power model is analytic at the origin of
its independent shift and power coordinates. -/
private lemma analyticAtRecenteredAbsPower (p center : ℝ) :
    AnalyticAt ℝ (recenteredAbsPower p center) 0 := by
  by_cases h : center = 0
  · have hFun : recenteredAbsPower p center = Prod.snd :=
      funext fun _ ↦ ite_eq_left h
    rw [hFun]
    exact analyticAt_snd
  -- Off zero the absolute value has locally constant sign, so log and exp give analyticity.
  have hShift : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ center + z.1) 0 :=
    analyticAt_const.add analyticAt_fst
  have hAtCenter : AnalyticAt ℝ (fun t : ℝ ↦ |t| ^ p) center := by
    have hAbs : AnalyticAt ℝ (fun t : ℝ ↦ |t|) center := by
      rcases lt_or_gt_of_ne h with hn | hp
      · refine analyticAt_id.neg.congr ?_
        filter_upwards [Iio_mem_nhds hn] with t ht
        exact (abs_of_neg ht).symm
      · refine analyticAt_id.congr ?_
        filter_upwards [Ioi_mem_nhds hp] with t ht
        exact (abs_of_pos ht).symm
    have hLog : AnalyticAt ℝ (fun t : ℝ ↦ Real.log |t| * p) center :=
      (hAbs.log (abs_pos.mpr h)).mul analyticAt_const
    have hExp : AnalyticAt ℝ Real.exp (Real.log |center| * p) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.exp_analytic _
    refine (hExp.comp (f := fun t : ℝ ↦ Real.log |t| * p) hLog).congr ?_
    filter_upwards [(isOpen_ne.preimage continuous_id).mem_nhds h] with t ht
    exact (Real.rpow_def_of_pos (abs_pos.mpr ht) p).symm
  have hShiftZero : center + (0 : ℝ × ℝ).1 = center := add_zero _
  have hFun : recenteredAbsPower p center = (fun z ↦ |center + z.1| ^ p) :=
    funext fun _ ↦ ite_eq_right h
  rw [hFun]
  exact hAtCenter.comp_of_eq hShift hShiftZero

/-- The finite feature map records a shift and the absolute
powers of its primal and gauge coordinates. -/
private noncomputable def gaugePowerFeatures {ι : Type*} (p : ℝ) (z : GaugeLevelPoint ι) :
    GaugeLevelPoint ι × GaugePowerPoint ι :=
  (z, (fun i ↦ |z.1.1 i| ^ p), |z.2.2.2.1| ^ p, |z.2.2.2.2| ^ p)

/-- A translated lift and its power coordinates are modeled
by an analytic map on the independent features. -/
private noncomputable def recenteredGaugeFeatures {ι : Type*} (p : ℝ) (w : GaugeLevelPoint ι)
    (z : GaugeLevelPoint ι × GaugePowerPoint ι) : GaugeLevelPoint ι × GaugePowerPoint ι :=
  (w + z.1, (fun i ↦ recenteredAbsPower p (w.1.1 i) (z.1.1.1 i, z.2.1 i)),
    recenteredAbsPower p w.2.2.2.1 (z.1.2.2.2.1, z.2.2.1),
    recenteredAbsPower p w.2.2.2.2 (z.1.2.2.2.2, z.2.2.2))

/-- The independent-feature model is analytic at zero. -/
private lemma analyticAtRecenteredGaugeFeatures {ι : Type*} [Fintype ι]
    (p : ℝ) (w : GaugeLevelPoint ι) : AnalyticAt ℝ (recenteredGaugeFeatures p w) 0 := by
  -- Each pair of input projections maps the origin to zero.
  apply (analyticAt_const.add analyticAt_fst).prod
  have hComp {g h : GaugeLevelPoint ι × GaugePowerPoint ι → ℝ} (c : ℝ)
      (hg : AnalyticAt ℝ g 0) (hh : AnalyticAt ℝ h 0) (hzero : (g 0, h 0) = 0) :=
    (analyticAtRecenteredAbsPower p c).comp_of_eq (hg.prod hh) hzero
  refine (AnalyticAt.pi fun i ↦ hComp (w.1.1 i) ?_ ?_ rfl).prod
    ((hComp w.2.2.2.1 ?_ ?_ rfl).prod (hComp w.2.2.2.2 ?_ ?_ rfl))
  · exact ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt _).comp
      (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst))
  · exact ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt _).comp
      (analyticAt_fst.comp analyticAt_snd)
  · exact analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp
      (analyticAt_snd.comp analyticAt_fst)))
  · exact analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  · exact analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp
      (analyticAt_snd.comp analyticAt_fst)))
  · exact analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)

/-- Translating after inserting the power features gives the
same point as inserting the powers of the translated coordinates. -/
private lemma recenteredGaugeFeatures_apply {ι : Type*} (p : ℝ) (w z : GaugeLevelPoint ι) :
    recenteredGaugeFeatures p w (gaugePowerFeatures p z) = gaugePowerFeatures p (w + z) := by
  -- Three applications of the scalar identity handle all power coordinates.
  refine Prod.ext rfl (Prod.ext (funext fun i ↦ recenteredAbsPower_apply ..) (Prod.ext ?_ ?_))
  · exact recenteredAbsPower_apply ..
  · exact recenteredAbsPower_apply ..

/-- The signed chart for the centered gauge has two
features on each powered coordinate, with exponents `1` and `p`. -/
private noncomputable def gaugeOrthantPowers {ι : Type*} [DecidableEq ι] (p : ℝ) :
    ((ι ⊕ Bool) ⊕ (ι ⊕ Bool)) → (ι ⊕ Bool) → ℝ :=
  Sum.elim (fun i j ↦ if j = i then 1 else 0) (fun i j ↦ if j = i then p else 0)

/-- The independent orthant features recover the signed
physical coordinates and their absolute powers. Ordinary axes are gap, `a`, and `b`. -/
private def gaugeOrthantRead {ι : Type*} (sgn : (ι ⊕ Bool) → Bool)
    (z : GeneralizedSemianalytic.MixedAxes ((ι ⊕ Bool) ⊕ (ι ⊕ Bool)) (Option Bool)) :
    GaugeLevelPoint ι × GaugePowerPoint ι :=
  let raw := fun i ↦ if sgn i then -z.1 (.inl i) else z.1 (.inl i)
  let pow := fun i ↦ z.1 (.inr i)
  (((fun i ↦ raw (.inl i), z.2 none), z.2 (some false), z.2 (some true),
    raw (.inr false), raw (.inr true)),
    (fun i ↦ pow (.inl i), pow (.inr false), pow (.inr true)))

/-- The independent orthant reader is analytic at every point. -/
private lemma analyticAtGaugeOrthantRead {ι : Type*} [Fintype ι]
    (sgn : (ι ⊕ Bool) → Bool) (z : GeneralizedSemianalytic.MixedAxes ((ι ⊕ Bool) ⊕ (ι ⊕ Bool)) (Option Bool)) :
    AnalyticAt ℝ (gaugeOrthantRead sgn) z := by
  -- Every reconstructed coordinate is either a projection or its negative.
  have hFeat (i : (ι ⊕ Bool) ⊕ (ι ⊕ Bool)) : AnalyticAt ℝ (fun x :
      GeneralizedSemianalytic.MixedAxes ((ι ⊕ Bool) ⊕ (ι ⊕ Bool)) (Option Bool) ↦ x.1 i) z :=
    ((ContinuousLinearMap.proj i : (_ → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_fst
  have hOrd (i : Option Bool) : AnalyticAt ℝ (fun x :
      GeneralizedSemianalytic.MixedAxes ((ι ⊕ Bool) ⊕ (ι ⊕ Bool)) (Option Bool) ↦ x.2 i) z :=
    ((ContinuousLinearMap.proj i : (_ → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_snd
  have hRaw (i : ι ⊕ Bool) : AnalyticAt ℝ (fun x :
      GeneralizedSemianalytic.MixedAxes ((ι ⊕ Bool) ⊕ (ι ⊕ Bool)) (Option Bool) ↦
        if sgn i then -x.1 (.inl i) else x.1 (.inl i)) z := by
    by_cases hi : sgn i = true
    · simp only [ite_eq_left hi]
      exact (hFeat (.inl i)).neg
    · simp only [ite_eq_right hi]
      exact hFeat (.inl i)
  exact (((AnalyticAt.pi fun i ↦ hRaw (.inl i)).prod (hOrd none)).prod
    ((hOrd (some false)).prod ((hOrd (some true)).prod
      ((hRaw (.inr false)).prod (hRaw (.inr true)))))).prod
    ((AnalyticAt.pi fun i ↦ hFeat (.inr (.inl i))).prod
      ((hFeat (.inr (.inr false))).prod (hFeat (.inr (.inr true)))))

/-- The mixed absolute-coordinate parametrization lifts
the origin to zero, and every centered physical point lifts on a signed orthant
with a representative tending continuously to zero. -/
private lemma existsGaugeOrthantParameters {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) :
    (monomialFeatureLift (κ := Option Bool) (gaugeOrthantPowers (ι := ι) p) 0 = 0) ∧
    ∃ param : GaugeLevelPoint ι → GeneralizedSemianalytic.MixedAxes (ι ⊕ Bool) (Option Bool),
      Continuous param ∧ param 0 = 0 ∧ ∀ v, 0 ≤ (param v).1 ∧
        ∃ sgn : (ι ⊕ Bool) → Bool,
          gaugeOrthantRead sgn (monomialFeatureLift (gaugeOrthantPowers p) (param v)) =
            gaugePowerFeatures p v := by
  classical
  have hOne (u : GeneralizedSemianalytic.MixedAxes (ι ⊕ Bool) (Option Bool)) (i : ι ⊕ Bool) :
      (monomialFeatureLift (gaugeOrthantPowers p) u).1 (.inl i) = u.1 i := by
    exact (monomialFeatureLift_axis (fun _ ↦ 1) u i).trans (Real.rpow_one _)
  have hPow (u : GeneralizedSemianalytic.MixedAxes (ι ⊕ Bool) (Option Bool)) (i : ι ⊕ Bool) :
      (monomialFeatureLift (gaugeOrthantPowers p) u).1 (.inr i) = u.1 i ^ p :=
    monomialFeatureLift_axis (fun _ ↦ p) u i
  constructor
  · -- The selected power is positive even when the other exponents vanish.
    refine Prod.ext (funext fun i ↦ ?_) rfl
    cases i with
    | inl i => exact hOne 0 i
    | inr i => exact (hPow 0 i).trans (Real.zero_rpow hp.ne')
  · let raw (v : GaugeLevelPoint ι) : (ι ⊕ Bool) → ℝ :=
      Sum.elim v.1.1 (fun b ↦ if b then v.2.2.2.2 else v.2.2.2.1)
    let ord (v : GaugeLevelPoint ι) : Option Bool → ℝ :=
      Option.elim' v.1.2 (fun b ↦ if b then v.2.2.1 else v.2.1)
    let param (v : GaugeLevelPoint ι) : GeneralizedSemianalytic.MixedAxes (ι ⊕ Bool) (Option Bool) :=
      (fun i ↦ |raw v i|, ord v)
    refine ⟨param, ?_, ?_, fun v ↦ ⟨fun i ↦ abs_nonneg _, ?_⟩⟩
    · -- The parameters are absolute values and unchanged scalar projections.
      refine (continuous_pi fun i ↦ Continuous.abs ?_).prodMk (continuous_pi fun i ↦ ?_)
      · cases i with
        | inl i => exact (continuous_apply i).comp (continuous_fst.comp continuous_fst)
        | inr b =>
          cases b
          · exact continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
          · exact continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
      · cases i with
        | none => exact continuous_snd.comp continuous_fst
        | some b =>
          cases b
          · exact continuous_fst.comp continuous_snd
          · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
    · refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · cases i with
        | inl i => exact abs_zero
        | inr b =>
          cases b
          · exact abs_zero
          · exact abs_zero
      · cases i with
        | none => rfl
        | some b =>
          cases b
          · rfl
          · rfl
    · -- Choosing signs of the original coordinates recovers the original point.
      let sgn (i : ι ⊕ Bool) := decide (raw v i < 0)
      have hRaw (i : ι ⊕ Bool) :
          (if sgn i then -(monomialFeatureLift (gaugeOrthantPowers p) (param v)).1 (.inl i)
            else (monomialFeatureLift (gaugeOrthantPowers p) (param v)).1 (.inl i)) = raw v i := by
        rw [hOne]
        by_cases hi : raw v i < 0
        · simp only [sgn, decide_eq_true_eq, hi, ite_true, param, abs_of_neg hi, neg_neg]
        · simp only [sgn, decide_eq_true_eq, hi, ite_false, param, abs_of_nonneg (le_of_not_gt hi)]
      refine ⟨sgn, Prod.ext ?_ ?_⟩
      · exact Prod.ext (Prod.ext (funext fun i ↦ hRaw (.inl i)) rfl)
          (Prod.ext rfl (Prod.ext rfl (Prod.ext (hRaw (.inr false)) (hRaw (.inr true)))))
      · exact Prod.ext (funext fun i ↦ hPow (param v) (.inl i))
          (Prod.ext (hPow (param v) (.inr false)) (hPow (param v) (.inr true)))

/-- The exponents of the signed gauge lift are nonnegative. -/
private lemma gaugeOrthantPowers_nonneg {ι : Type*} [DecidableEq ι] {p : ℝ} (hp : 0 ≤ p) :
    ∀ a j, 0 ≤ gaugeOrthantPowers (ι := ι) p a j := by
  -- The two feature families use only `0`, `1`, and `p`.
  intro a j
  cases a with
  | inl i => exact ite_nonneg zero_le_one le_rfl
  | inr i => exact ite_nonneg hp le_rfl

/-- On the lifted orthant, the independent powers read by
the signed gauge map agree with the absolute powers of its physical output. -/
private lemma gaugePowerFeatures_orthant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (sgn : (ι ⊕ Bool) → Bool) (u : GeneralizedSemianalytic.MixedAxes (ι ⊕ Bool) (Option Bool))
    (hu : 0 ≤ u.1) :
    let z := monomialFeatureLift (gaugeOrthantPowers p) u
    gaugePowerFeatures p (gaugeOrthantRead sgn z).1 = gaugeOrthantRead sgn z := by
  -- Each absolute coordinate ignores the sign and leaves the nonnegative parameter.
  let z := monomialFeatureLift (gaugeOrthantPowers p) u
  have hRaw (i : ι ⊕ Bool) : z.1 (.inl i) = u.1 i :=
    (monomialFeatureLift_axis (fun _ ↦ 1) u i).trans (Real.rpow_one _)
  have hPow (i : ι ⊕ Bool) : z.1 (.inr i) = u.1 i ^ p :=
    monomialFeatureLift_axis (fun _ ↦ p) u i
  have hAbs (i : ι ⊕ Bool) :
      |if sgn i then -z.1 (.inl i) else z.1 (.inl i)| ^ p = z.1 (.inr i) := by
    rw [hRaw, hPow]
    split_ifs
    · rw [abs_neg, abs_of_nonneg (hu i)]
    · rw [abs_of_nonneg (hu i)]
  exact Prod.ext rfl (Prod.ext (funext fun i ↦ hAbs (.inl i))
    (Prod.ext (hAbs (.inr false)) (hAbs (.inr true))))

/-- Restricting a monomial to a coordinate face either
kills the monomial or deletes all pinned axes from the product. -/
private lemma monomialOnPinnedFace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (live : Finset ι) (x : ι → ℝ) (q : ι → ℝ) (hPin : ∀ i ∉ live, x i = 0) :
    (∏ i, x i ^ q i) = if ∃ i ∉ live, q i ≠ 0 then 0 else
      ∏ i : {i // i ∈ live}, x i ^ q i := by
  by_cases hKill : ∃ i ∉ live, q i ≠ 0
  · -- One nonzero exponent on a pinned coordinate annihilates the whole product.
    rw [ite_eq_left hKill]
    obtain ⟨i, hi, hqi⟩ := hKill
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((congrArg (fun t : ℝ ↦ t ^ q i)
      (hPin i hi)).trans (Real.zero_rpow hqi))
  · -- All other pinned factors are `0 ^ 0`, hence contribute one.
    rw [ite_eq_right hKill]
    have hOne (i) (hi : i ∈ liveᶜ) : x i ^ q i = 1 := by
      have hqi : q i = 0 := not_not.mp fun h ↦ hKill ⟨i, Finset.mem_compl.mp hi, h⟩
      rw [hqi, Real.rpow_zero]
    have hpinned : (∏ i ∈ liveᶜ, x i ^ q i) = 1 :=
      (Finset.prod_congr rfl hOne).trans Finset.prod_const_one
    have hdrop : (∏ i ∈ live, x i ^ q i) * (∏ i ∈ liveᶜ, x i ^ q i) =
        ∏ i ∈ live, x i ^ q i := by
      rw [hpinned, mul_one]
    calc
      _ = (∏ i ∈ live, x i ^ q i) * ∏ i ∈ liveᶜ, x i ^ q i :=
        (Finset.prod_mul_prod_compl live (fun i ↦ x i ^ q i)).symm
      _ = (∏ i ∈ live, x i ^ q i) := hdrop
      _ = _ := Finset.prod_subtype live (fun _ ↦ Iff.rfl) _

/-- The positive part of a nonvanishing continuous unit
on a compact enclosure lies in a compact subset where the unit stays positive. -/
private lemma existsCompactPositiveUnitEnclosure {X : Type*} [TopologicalSpace X] {u : X → ℝ}
    {D K : Set X} (hK : IsCompact K) (hClosed : IsClosed K) (hD : D ⊆ K)
    (hNe : D.Nonempty) (hC : ContinuousOn u K) (hNonzero : ∀ x ∈ K, u x ≠ 0)
    (hPos : ∀ x ∈ D, 0 < u x) :
    ∃ K' ⊆ K, D ⊆ K' ∧ IsCompact K' ∧ K'.Nonempty ∧ ∀ x ∈ K', 0 < u x := by
  -- The minimum of the absolute value is positive before choosing the positive branch.
  obtain ⟨x, hx, hMin⟩ := hK.exists_isMinOn (hNe.mono hD) hC.abs
  have hBound : ∀ y ∈ D, |u x| ≤ u y := fun y hy ↦
    (hMin (hD hy)).trans_eq (abs_of_pos (hPos y hy))
  let K' := K ∩ u ⁻¹' Set.Ici |u x|
  have hDK' : D ⊆ K' := fun y hy ↦ ⟨hD hy, hBound y hy⟩
  refine ⟨K', Set.inter_subset_left, hDK', ?_, hNe.mono hDK', ?_⟩
  · exact hK.of_isClosed_subset (hC.preimage_isClosed_of_isClosed hClosed isClosed_Ici)
      Set.inter_subset_left
  · exact fun y hy ↦ (abs_pos.mpr (hNonzero x hx)).trans_le hy.2

/-- Extending a live exponent vector by zero along the
ordinary axes preserves its monomial after reindexing all face parameters. -/
private lemma prodFaceExponents {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : Fin d ≃ ι ⊕ κ) (x : Fin d → ℝ) (q : ι → ℝ) :
    (∏ i, x i ^ Sum.elim q (fun _ ↦ 0) (e i)) = ∏ j, x (e.symm (.inl j)) ^ q j := by
  -- Reindex once, then remove the ordinary-axis factors, all of exponent zero.
  have hSum : (∏ j, x (e.symm j) ^ Sum.elim q (fun _ ↦ 0) j) =
      ∏ j, x (e.symm (.inl j)) ^ q j := by
    rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Real.rpow_zero, Finset.prod_const_one, mul_one]
  calc
    _ = ∏ j, x (e.symm j) ^ Sum.elim q (fun _ ↦ 0) j :=
      Fintype.prod_equiv e _ _ fun i ↦ congrArg (fun t ↦ t ^ Sum.elim q (fun _ ↦ 0) (e i))
        (congrArg x (e.symm_apply_apply i).symm)
    _ = _ := hSum

/-- An independent feature selecting one reindexed
coordinate has value exactly that coordinate. -/
private lemma prodCoordinateExponents {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    (∏ j, x j ^ (if j = i then (1 : ℝ) else 0)) = x i := by
  -- This is the exponent-one case of a single-coordinate feature.
  simp [Finset.prod_ite_eq']

/-- A nonempty positive piece of a mixed chart face is a
finite-feature level image if the level monomial survives on that face. -/
private lemma GeneralizedSemianalytic.MixedFeatureChart.existsPositiveFaceImage {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {gap : E → ℝ} (c : GeneralizedSemianalytic.MixedFeatureChart E)
    {unit : GeneralizedSemianalytic.MixedAxes (Fin c.featureCount) (Fin c.ordinaryDim) → ℝ}
    (hUnit : AnalyticOnNhd ℝ unit c.featureOpen)
    (hUnitNe : ∀ x ∈ c.enclosure, unit (monomialFeatureLift c.powers x) ≠ 0)
    {q : Fin c.generalizedDim → ℝ} (hQ : ∀ j, 0 ≤ q j)
    (hFactor : ∀ x ∈ c.openDomain ∩ {y | 0 ≤ y.1},
      gap (c.coordinates (monomialFeatureLift c.powers x)) =
        unit (monomialFeatureLift c.powers x) * ∏ j, x.1 j ^ q j)
    (live : Finset (Fin c.generalizedDim)) (hQPin : ∀ j ∉ live, q j = 0)
    {V : Set (GeneralizedSemianalytic.MixedAxes (Fin c.featureCount) (Fin c.ordinaryDim))} (hV : IsOpen V)
    (hPositive : ∀ z ∈ V ∩ c.featureOpen, 0 < unit z) :
    let D := {x ∈ c.openDomain | (∀ j ∈ live, 0 < x.1 j) ∧ (∀ j ∉ live, x.1 j = 0) ∧
      monomialFeatureLift c.powers x ∈ V}
    D.Nonempty → KurdykaLojasiewicz.IsFiniteFeatureLevelImage (fun v ↦ (gap v : EReal))
      ((c.coordinates ∘ monomialFeatureLift c.powers) '' D) := by
  classical
  dsimp only
  intro hNonempty
  let D := {x ∈ c.openDomain | (∀ j ∈ live, 0 < x.1 j) ∧ (∀ j ∉ live, x.1 j = 0) ∧
      monomialFeatureLift c.powers x ∈ V}
  let I := {j : Fin c.generalizedDim // j ∈ live}
  let J := I ⊕ Fin c.ordinaryDim
  let A := Fin c.featureCount ⊕ Fin c.ordinaryDim
  let e := (Fintype.equivFin J).symm
  let a := (Fintype.equivFin A).symm
  -- Translate the ordinary coordinates strictly into the positive orthant.
  obtain ⟨R, hR⟩ := c.isCompact_enclosure.isBounded.exists_norm_le
  let B := R + 1
  let project (x : GeneralizedSemianalytic.MixedAxes (Fin c.generalizedDim) (Fin c.ordinaryDim)) :
      Fin (Fintype.card J) → ℝ :=
    fun i ↦ Sum.elim (fun j : I ↦ x.1 j) (fun j ↦ x.2 j + B) (e i)
  let insert (u : Fin (Fintype.card J) → ℝ) :
      GeneralizedSemianalytic.MixedAxes (Fin c.generalizedDim) (Fin c.ordinaryDim) :=
    (fun j ↦ if hj : j ∈ live then u (e.symm (.inl ⟨j, hj⟩)) else 0,
      fun j ↦ u (e.symm (.inr j)) - B)
  have hInsert : Continuous insert := by
    refine (continuous_pi fun j ↦ ?_).prodMk
      (continuous_pi fun j ↦ (continuous_apply _).sub continuous_const)
    by_cases hj : j ∈ live
    · simpa only [insert, dite_eq_left hj] using
        (continuous_apply (e.symm (.inl ⟨j, hj⟩)))
    · simpa only [insert, dite_eq_right hj] using
        (continuous_const : Continuous (fun _ : Fin (Fintype.card J) → ℝ ↦ (0 : ℝ)))
  have hProject : Continuous project := by
    refine continuous_pi fun i ↦ ?_
    dsimp only [project]
    cases e i with
    | inl j => exact (continuous_apply j.val).comp continuous_fst
    | inr j => exact ((continuous_apply j).comp continuous_snd).add continuous_const
  have hPin (u : Fin (Fintype.card J) → ℝ) (j) (hj : j ∉ live) : (insert u).1 j = 0 :=
    dite_eq_right hj
  have hLive (u : Fin (Fintype.card J) → ℝ) (j : I) :
      (insert u).1 j = u (e.symm (.inl j)) := dite_eq_left j.2
  have hInv (x) (hx : ∀ j ∉ live, x.1 j = 0) : insert (project x) = x := by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · by_cases hj : j ∈ live
      · simp only [insert, dite_eq_left hj, project, e.apply_symm_apply, Sum.elim_inl]
      · exact (hPin (project x) j hj).trans (hx j hj).symm
    · simp only [insert, project, e.apply_symm_apply, Sum.elim_inr, add_sub_cancel_right]
  have hInv' (u) : project (insert u) = u := by
    funext i
    dsimp only [project]
    cases hi : e i with
    | inl j =>
      rw [Sum.elim_inl, hLive, ← hi, e.symm_apply_apply]
    | inr j =>
      rw [Sum.elim_inr]
      have hKey : e.symm (.inr j) = i := (congrArg e.symm hi).symm.trans (e.symm_apply_apply i)
      simp only [insert, sub_add_cancel, hKey]
  have hOrdPos (x) (hx : x ∈ c.enclosure) (j) : 0 < x.2 j + B := by
    have hNorm : ‖x.2 j‖ ≤ R := (norm_le_pi_norm x.2 j).trans
      ((norm_snd_le x).trans (hR x hx))
    have hLower := neg_abs_le (x.2 j)
    rw [Real.norm_eq_abs] at hNorm
    dsimp only [B]
    linarith
  -- The independent feature reader inserts zero for killed features and
  -- subtracts the shift from each ordinary coordinate.
  let killed (k : Fin c.featureCount) := ∃ j ∉ live, c.powers k j ≠ 0
  let read (v : Fin (Fintype.card A) → ℝ) :
      GeneralizedSemianalytic.MixedAxes (Fin c.featureCount) (Fin c.ordinaryDim) :=
    (fun k ↦ if killed k then 0 else v (a.symm (.inl k)),
      fun j ↦ v (a.symm (.inr j)) - B)
  let powers (k : Fin (Fintype.card A)) (i : Fin (Fintype.card J)) : ℝ :=
    Sum.elim (fun k ↦ Sum.elim (fun j : I ↦ c.powers k j) (fun _ ↦ 0) (e i))
      (fun j ↦ if i = e.symm (.inr j) then 1 else 0) (a k)
  let lift (u : Fin (Fintype.card J) → ℝ) (k : Fin (Fintype.card A)) := ∏ i, u i ^ powers k i
  let exponent (i : Fin (Fintype.card J)) : ℝ := Sum.elim (fun j : I ↦ q j) (fun _ ↦ 0) (e i)
  have hPowers (k i) : 0 ≤ powers k i := by
    dsimp only [powers]
    cases a k with
    | inl k =>
      cases e i with
      | inl j => exact c.powers_nonneg k j
      | inr j => exact le_rfl
    | inr j => exact ite_nonneg zero_le_one le_rfl
  have hExponent (i) : 0 ≤ exponent i := by
    dsimp only [exponent]
    cases e i with
    | inl j => exact hQ j
    | inr j => exact le_rfl
  have hLift : Continuous lift := continuous_pi fun k ↦
    continuous_finsetProd _ fun i _ ↦ (Real.continuous_rpow_const (hPowers k i)).comp
      (continuous_apply i)
  have hProjection (k : Fin (Fintype.card A)) :
      ContDiff ℝ 1 (fun v : Fin (Fintype.card A) → ℝ ↦ v k) :=
    (ContinuousLinearMap.proj k : (_ → ℝ) →L[ℝ] ℝ).contDiff
  have hRead : ContDiff ℝ 1 read := by
    refine (contDiff_pi.2 fun k ↦ ?_).prodMk (contDiff_pi.2 fun j ↦ ?_)
    · by_cases hk : killed k
      · simp only [read, ite_eq_left hk]
        exact contDiff_const
      · simp only [read, ite_eq_right hk]
        exact hProjection _
    · exact (hProjection _).sub contDiff_const
  have hMonomial (u) (r : Fin c.generalizedDim → ℝ) :
      (∏ j, (insert u).1 j ^ r j) = if ∃ j ∉ live, r j ≠ 0 then 0 else
        ∏ i, u i ^ Sum.elim (fun j : I ↦ r j) (fun _ ↦ 0) (e i) := by
    rw [monomialOnPinnedFace live _ _ (hPin u), prodFaceExponents]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ congrArg (fun b : ℝ ↦ b ^ r j) (hLive u j)
  have hReadLift (u) : read (lift u) = monomialFeatureLift c.powers (insert u) := by
    refine Prod.ext (funext fun k ↦ ?_) (funext fun j ↦ ?_)
    · simp only [read, lift, powers, a.apply_symm_apply, Sum.elim_inl, monomialFeatureLift]
      exact (hMonomial u (c.powers k)).symm
    · simp only [read, lift, powers, a.apply_symm_apply, Sum.elim_inr, prodCoordinateExponents,
        monomialFeatureLift, insert]
  have hGapMonomial (u) : (∏ j, (insert u).1 j ^ q j) = ∏ i, u i ^ exponent i := by
    have hn : ¬ ∃ j ∉ live, q j ≠ 0 := fun ⟨j, hj, hq⟩ ↦ hq (hQPin j hj)
    rw [hMonomial, ite_eq_right hn]
  -- The pulled-back domain is open in the live coordinates. Projecting the
  -- compact closed face of the old enclosure gives its compact enclosure.
  let K := project '' (c.enclosure ∩ {x | ∀ j ∉ live, x.1 j = 0})
  let P := {u : Fin (Fintype.card J) → ℝ | ∀ i, 0 < u i}
  let O := insert ⁻¹' c.openDomain ∩ (P ∩ (monomialFeatureLift c.powers ∘ insert) ⁻¹' V)
  have hK : IsCompact K := by
    refine (c.isCompact_enclosure.inter_right ?_).image hProject
    have hFace : {x : GeneralizedSemianalytic.MixedAxes (Fin c.generalizedDim) (Fin c.ordinaryDim) |
        ∀ j ∉ live, x.1 j = 0} = ⋂ j, ⋂ _ : j ∉ live, {x | x.1 j = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hFace]
    refine isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
    have hProj : Continuous fun x : GeneralizedSemianalytic.MixedAxes (Fin c.generalizedDim) (Fin c.ordinaryDim) ↦
        x.1 j := (continuous_apply j).comp continuous_fst
    exact isClosed_eq hProj continuous_const
  have hO : IsOpen O := by
    have hP : P = ⋂ i : Fin (Fintype.card J), (fun u : Fin (Fintype.card J) → ℝ ↦ u i) ⁻¹'
        Set.Ioi (0 : ℝ) := by
      ext u
      simp only [P, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi]
    exact (c.isOpen_openDomain.preimage hInsert).inter
      ((hP.symm ▸ isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)).inter
        (hV.preimage ((continuous_monomialFeatureLift c.powers_nonneg).comp hInsert)))
  have hKD (u) (hu : u ∈ K) : insert u ∈ c.enclosure := by
    obtain ⟨x, hx, rfl⟩ := hu
    simpa only [hInv x hx.2] using hx.1
  have hKNonneg (u) (hu : u ∈ K) (i) : 0 ≤ u i := by
    obtain ⟨x, hx, rfl⟩ := hu
    dsimp only [project]
    cases e i with
    | inl j => exact c.enclosure_nonneg x hx.1 j
    | inr j => exact (hOrdPos x hx.1 j).le
  have hDEnc (x) (hx : x ∈ D) : x ∈ c.enclosure := by
    refine c.domain_subset ⟨hx.1, fun j ↦ ?_⟩
    by_cases hj : j ∈ live
    · exact (hx.2.1 j hj).le
    · rw [hx.2.2.1 j hj]
      exact le_rfl
  have hDO (x) (hx : x ∈ D) : project x ∈ O := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Set.mem_preimage, hInv x hx.2.2.1] using hx.1
    · intro i
      dsimp only [project]
      cases e i with
      | inl j => exact hx.2.1 j j.2
      | inr j => exact hOrdPos x (hDEnc x hx) j
    · simpa only [Set.mem_preimage, Function.comp_apply, hInv x hx.2.2.1] using hx.2.2.2
  have hOD (u) (hu : u ∈ O) : insert u ∈ D :=
    ⟨hu.1, fun j hj ↦ (hLive u ⟨j, hj⟩).symm ▸ hu.2.1 (e.symm (.inl ⟨j, hj⟩)),
      hPin u, hu.2.2⟩
  have hOK : O ⊆ K := fun u hu ↦
    ⟨insert u, ⟨hDEnc _ (hOD u hu), hPin u⟩, hInv' u⟩
  have hONe : O.Nonempty := by
    obtain ⟨x, hx⟩ := hNonempty
    exact ⟨project x, hDO x hx⟩
  -- The gap unit is nonzero on the enclosure and positive on the retained piece.
  let W := read ⁻¹' c.featureOpen
  have hMaps : Set.MapsTo lift K W := by
    intro u hu
    simpa only [W, Set.mem_preimage, hReadLift] using c.mapsTo_featureOpen (hKD u hu)
  have hPrimal := (c.analytic_coordinates.contDiffOn c.isOpen_featureOpen.uniqueDiffOn).comp
    hRead.contDiffOn (Set.mapsTo_preimage read c.featureOpen)
  have hSmooth := (hUnit.contDiffOn c.isOpen_featureOpen.uniqueDiffOn).comp
    hRead.contDiffOn (Set.mapsTo_preimage read c.featureOpen)
  have hNe (u) (hu : u ∈ K) : (unit ∘ read ∘ lift) u ≠ 0 := by
    simpa only [Function.comp_apply, hReadLift] using hUnitNe (insert u) (hKD u hu)
  have hPos (u) (hu : u ∈ O) : 0 < (unit ∘ read ∘ lift) u := by
    rw [Function.comp_apply, Function.comp_apply, hReadLift]
    exact hPositive _ ⟨hu.2.2, c.mapsTo_featureOpen (hKD u (hOK hu))⟩
  obtain ⟨K', hK'K, hOK', hK', hK'Ne, hK'Pos⟩ := existsCompactPositiveUnitEnclosure
    hK hK.isClosed hOK hONe (hSmooth.continuousOn.comp hLift.continuousOn hMaps) hNe hPos
  refine ⟨_, _, O, K', W, powers, c.coordinates ∘ read, unit ∘ read, exponent,
    hO, hOK', hK', hK'Ne, c.isOpen_featureOpen.preimage hRead.continuous,
    fun u hu ↦ hKNonneg u (hK'K hu), fun _ hu ↦ hu.2.1, hPowers, hExponent,
    hPrimal, hSmooth, hMaps.mono_left hK'K, hK'Pos, ?_, ?_⟩
  · -- Transport the mixed factorization into the face's independent features.
    intro u hu
    have hx := hOD u hu
    have hFactor' := hFactor (insert u) ⟨hx.1, c.enclosure_nonneg _ (hDEnc _ hx)⟩
    have hGap' : gap (c.coordinates (read (lift u))) =
        unit (read (lift u)) * ∏ j, u j ^ exponent j := by
      rw [hReadLift, hFactor', hGapMonomial]
    exact congrArg Real.toEReal hGap'
  · -- Project and insert give both directions of the image identity.
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨insert u, hOD u hu, congrArg c.coordinates (hReadLift u).symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨project x, hDO x hx, ?_⟩
      exact congrArg c.coordinates ((hReadLift (project x)).trans
        (congrArg (monomialFeatureLift c.powers) (hInv x hx.2.2.1)))

/-- On a mixed chart, the positive-level part splits into
finitely many finite-feature images on which the tests have constant signs. -/
private lemma GeneralizedSemianalytic.MixedFeatureChart.existsSignImages {E β : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype β] (c : GeneralizedSemianalytic.MixedFeatureChart E)
    (test : Option β → E → ℝ) (f : ∀ i, GeneralizedSemianalytic.MixedFeatureFactor c (test i)) :
    ∃ images : Finset (Set E),
      (∀ s ∈ images, KurdykaLojasiewicz.IsFiniteFeatureLevelImage (fun y ↦ (test none y : EReal)) s) ∧
      (∀ s ∈ images, s ⊆ (c.coordinates ∘ monomialFeatureLift c.powers) ''
        (c.openDomain ∩ {x | 0 ≤ x.1})) ∧
      (∀ s ∈ images, ∀ x ∈ s, ∀ y ∈ s, ∀ i : β,
        SignType.sign (test (some i) x) = SignType.sign (test (some i) y)) ∧
      ∀ x ∈ c.openDomain ∩ {y | 0 ≤ y.1},
        0 < test none (c.coordinates (monomialFeatureLift c.powers x)) →
        ∃ s ∈ images, c.coordinates (monomialFeatureLift c.powers x) ∈ s := by
  classical
  let lift := monomialFeatureLift (κ := Fin c.ordinaryDim) c.powers
  by_cases hg : (f none).isZero = true
  · -- A chart in the zero fiber contributes no positive image.
    refine ⟨∅, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · intro x hx hPos
      rw [(f none).factor_eq x hx, ite_eq_left hg] at hPos
      exact (lt_irrefl _ hPos).elim
  have hGap (x) (hx : x ∈ c.openDomain ∩ {y | 0 ≤ y.1}) :
      test none (c.coordinates (lift x)) =
        (f none).unit (lift x) * ∏ j, x.1 j ^ (f none).exponent j :=
    ((f none).factor_eq x hx).trans (ite_eq_right hg)
  -- A face label records the live axes; the sign label records every test unit.
  let V (sgn : β → Bool) := c.featureOpen ∩
    ((f none).unit ⁻¹' Set.Ioi 0 ∩ ⋂ i : β,
      (f (some i)).unit ⁻¹' (if sgn i then Set.Ioi 0 else Set.Iio 0))
  have hV (sgn) : IsOpen (V sgn) := by
    have hUnit (i) := ((f i).analytic_unit.contDiffOn (n := 1)
      c.isOpen_featureOpen.uniqueDiffOn).continuousOn
    have hInt : V sgn = (c.featureOpen ∩ (f none).unit ⁻¹' Set.Ioi 0) ∩
        ⋂ i : β, c.featureOpen ∩
          (f (some i)).unit ⁻¹' (if sgn i then Set.Ioi 0 else Set.Iio 0) := by
      ext z
      simp only [V, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, fun i ↦ ⟨h.1, h.2.2 i⟩⟩,
        fun h ↦ ⟨h.1.1, h.1.2, fun i ↦ (h.2 i).2⟩⟩
    rw [hInt]
    refine ((hUnit none).isOpen_inter_preimage c.isOpen_featureOpen isOpen_Ioi).inter
      (isOpen_iInter_of_finite fun i ↦
        (hUnit (some i)).isOpen_inter_preimage c.isOpen_featureOpen ?_)
    split_ifs
    · exact isOpen_Ioi
    · exact isOpen_Iio
  let Label := Finset (Fin c.generalizedDim) × (β → Bool)
  let D (k : Label) := {x ∈ c.openDomain | (∀ j ∈ k.1, 0 < x.1 j) ∧
    (∀ j ∉ k.1, x.1 j = 0) ∧ lift x ∈ V k.2}
  let image (k : Label) := (c.coordinates ∘ lift) '' D k
  let surviving (k : Label) := ∀ j ∉ k.1, (f none).exponent j = 0
  let labels : Finset Label := Finset.univ.filter fun k ↦ surviving k ∧ (D k).Nonempty
  have hDomain (k : Label) (x) (hx : x ∈ D k) : x ∈ c.openDomain ∩ {y | 0 ≤ y.1} := by
    refine ⟨hx.1, fun j ↦ ?_⟩
    by_cases hj : j ∈ k.1
    · exact (hx.2.1 j hj).le
    · exact (hx.2.2.1 j hj).symm ▸ le_rfl
  have hMonomial (k : Label) (x) (hx : x ∈ D k) (q : Fin c.generalizedDim → ℝ) :
      (∏ j, x.1 j ^ q j) = if ∃ j ∉ k.1, q j ≠ 0 then 0 else
        ∏ j : {j // j ∈ k.1}, x.1 j ^ q j := by
    have h := monomialOnPinnedFace k.1 x.1 q hx.2.2.1
    by_cases hz : ∃ j ∉ k.1, q j ≠ 0
    · simpa only [ite_eq_left hz] using h
    · simpa only [ite_eq_right hz] using h
  refine ⟨labels.image image, ?_, ?_, ?_, ?_⟩
  · -- Discard empty labels and export every remaining positive face.
    intro s hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hq, hne⟩ := (Finset.mem_filter.mp hk).2
    exact c.existsPositiveFaceImage (f none).analytic_unit (f none).unit_ne
      (f none).exponent_nonneg hGap k.1 hq (hV k.2) (fun _ hz ↦ hz.1.2.1) hne
  · intro s hs
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
    exact Set.image_mono (hDomain k)
  · -- The sign is determined by the label, irrespective of the chosen point.
    intro s hs
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ i
    let factor := f (some i)
    have hFactor (z) (hz : z ∈ D k) : test (some i) ((c.coordinates ∘ lift) z) =
        if factor.isZero then 0 else factor.unit (lift z) * ∏ j, z.1 j ^ factor.exponent j :=
      factor.factor_eq z (hDomain k z hz)
    rw [hFactor x hx, hFactor y hy]
    by_cases hz : factor.isZero = true
    · simp only [ite_eq_left hz]
    simp only [ite_eq_right hz, hMonomial k x hx, hMonomial k y hy]
    by_cases hk : ∃ j ∉ k.1, factor.exponent j ≠ 0
    · simp only [ite_eq_left hk, mul_zero]
    simp only [ite_eq_right hk]
    have hProd (z) (hz : z ∈ D k) : 0 < ∏ j : {j // j ∈ k.1}, z.1 j ^ factor.exponent j :=
      Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hz.2.1 j j.2) _
    have hSign (z) (hz : z ∈ D k) : factor.unit (lift z) ∈
        (if k.2 i then Set.Ioi 0 else Set.Iio 0) := Set.mem_iInter.mp hz.2.2.2.2.2 i
    by_cases hi : k.2 i = true
    · have hPos (z) (hz : z ∈ D k) : 0 < factor.unit (lift z) := by
        simpa only [ite_eq_left hi, Set.mem_Ioi] using hSign z hz
      exact (sign_eq_one_iff.mpr (mul_pos (hPos x hx) (hProd x hx))).trans
        (sign_eq_one_iff.mpr (mul_pos (hPos y hy) (hProd y hy))).symm
    · have hNeg (z) (hz : z ∈ D k) : factor.unit (lift z) < 0 := by
        simpa only [ite_eq_right hi, Set.mem_Iio] using hSign z hz
      exact (sign_eq_neg_one_iff.mpr (mul_neg_of_neg_of_pos (hNeg x hx) (hProd x hx))).trans
        (sign_eq_neg_one_iff.mpr (mul_neg_of_neg_of_pos (hNeg y hy) (hProd y hy))).symm
  · -- The live axes and the unit signs at a positive point provide its label.
    intro x hx hPos
    let live := Finset.univ.filter fun j ↦ 0 < x.1 j
    let sgn (i : β) := decide (0 < (f (some i)).unit (lift x))
    let k : Label := (live, sgn)
    have hLive (j) (hj : j ∈ live) : 0 < x.1 j := (Finset.mem_filter.mp hj).2
    have hPin (j) (hj : j ∉ live) : x.1 j = 0 :=
      le_antisymm (le_of_not_gt fun hp ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)) (hx.2 j)
    have hNoKill : ¬ ∃ j ∉ live, (f none).exponent j ≠ 0 := by
      intro hKill
      rw [hGap x hx, monomialOnPinnedFace live _ _ hPin, ite_eq_left hKill, mul_zero] at hPos
      exact lt_irrefl _ hPos
    have hUnitPos : 0 < (f none).unit (lift x) := by
      have hProd : 0 < ∏ j, x.1 j ^ (f none).exponent j := by
        rw [monomialOnPinnedFace live _ _ hPin, ite_eq_right hNoKill]
        exact Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hLive j j.2) _
      rw [hGap x hx] at hPos
      exact pos_of_mul_pos_left hPos hProd.le
    have hEncl := c.domain_subset hx
    have hVD : lift x ∈ V sgn := by
      refine ⟨c.mapsTo_featureOpen hEncl, hUnitPos, Set.mem_iInter.mpr fun i ↦ ?_⟩
      by_cases hi : 0 < (f (some i)).unit (lift x)
      · simpa only [Set.mem_preimage, sgn, decide_eq_true_eq, ite_eq_left hi, Set.mem_Ioi] using hi
      · have hNeg := lt_of_le_of_ne (le_of_not_gt hi) ((f (some i)).unit_ne x hEncl)
        have hSgn : ¬ sgn i = true := fun h ↦ hi (decide_eq_true_eq.mp h)
        simpa only [Set.mem_preimage, ite_eq_right hSgn, Set.mem_Iio] using hNeg
    have hxD : x ∈ D k := ⟨hx.1, hLive, hPin, hVD⟩
    exact ⟨image k, Finset.mem_image.mpr ⟨k,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ not_not.mp fun h ↦
        hNoKill ⟨j, hj, h⟩, ⟨x, hxD⟩⟩, rfl⟩, ⟨x, hxD, rfl⟩⟩

/-- One signed orthant gives local positive-level images
with fixed signs in the physical gauge coordinates. -/
private lemma existsOrthantGaugeSignImages {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) {w : GaugeLevelPoint ι} (hZero : gaugeLevelGap w = 0)
    (tests : Finset (GaugeLevelPoint ι × GaugePowerPoint ι → ℝ))
    (hAnalytic : ∀ g ∈ tests, AnalyticAt ℝ g 0) (sgn : (ι ⊕ Bool) → Bool)
    (hCenter : monomialFeatureLift (gaugeOrthantPowers p)
      (0 : GeneralizedSemianalytic.MixedAxes (ι ⊕ Bool) (Option Bool)) = 0) :
    ∃ V : Set (GeneralizedSemianalytic.MixedAxes (ι ⊕ Bool) (Option Bool)), IsOpen V ∧ 0 ∈ V ∧
      ∃ images : Finset (Set (GaugeLevelPoint ι)),
        (∀ s ∈ images, KurdykaLojasiewicz.IsFiniteFeatureLevelImage (fun v ↦ (gaugeLevelGap v : EReal)) s) ∧
        (∀ s ∈ images, ∀ x ∈ s, ∀ y ∈ s, ∀ g ∈ tests,
          SignType.sign (g (gaugePowerFeatures p (x - w))) =
            SignType.sign (g (gaugePowerFeatures p (y - w)))) ∧
        ∀ u ∈ V, 0 ≤ u.1 → 0 < u.2 none →
          ∃ s ∈ images, w + (gaugeOrthantRead sgn
            (monomialFeatureLift (gaugeOrthantPowers p) u)).1 ∈ s := by
  classical
  let X := GeneralizedSemianalytic.MixedAxes ((ι ⊕ Bool) ⊕ (ι ⊕ Bool)) (Option Bool)
  let P (z : X) := w + (gaugeOrthantRead sgn z).1
  let gap (z : X) := z.2 none
  let test : Option tests → X → ℝ := Option.elim' gap (fun i ↦ i.val ∘ gaugeOrthantRead sgn)
  have hReadZero : gaugeOrthantRead sgn (0 : X) = 0 := by
    simp [gaugeOrthantRead, neg_zero]
    rfl
  have hAt (i : Option tests) : AnalyticAt ℝ (test i) 0 := by
    cases i with
    | none =>
      exact ((ContinuousLinearMap.proj none : (Option Bool → ℝ) →L[ℝ] ℝ).analyticAt _).comp
        analyticAt_snd
    | some i => exact (hAnalytic i i.2).comp_of_eq (analyticAtGaugeOrthantRead sgn _) hReadZero
  -- Normalize in independent features. The image stays on the lifted orthant.
  obtain ⟨V, hV, hVZero, charts, hFactors, hInside, hCover⟩ :=
    GeneralizedSemianalytic.exists_local_normalized_mixed_charts _ (gaugeOrthantPowers_nonneg hp.le)
      (Finset.univ.image test) (fun g hg ↦
        let ⟨i, _, hi⟩ := Finset.mem_image.mp hg
        hi ▸ hAt i) hCenter
  have hFactor (c : charts) (i : Option tests) : Nonempty (GeneralizedSemianalytic.MixedFeatureFactor c.val (test i)) :=
    hFactors c c.2 _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hPieces (c : charts) := c.val.existsSignImages test fun i ↦ Classical.choice (hFactor c i)
  choose images hImg hSubset hSigns hPositive using hPieces
  have hP : ContDiff ℝ 1 P := by
    refine contDiffOn_univ.mp (AnalyticOnNhd.contDiffOn ?_ uniqueDiffOn_univ)
    intro z _
    exact analyticAt_const.add (analyticAt_fst.comp (analyticAtGaugeOrthantRead sgn z))
  have hGap (z : X) : gaugeLevelGap (P z) = gap z :=
    (congrArg (fun t : ℝ ↦ t + gap z) hZero).trans (zero_add _)
  have hTest (z : X) (hz : z ∈ monomialFeatureLift (gaugeOrthantPowers p) '' {u | 0 ≤ u.1}) :
      gaugePowerFeatures p (P z - w) = gaugeOrthantRead sgn z := by
    obtain ⟨u, hu, rfl⟩ := hz
    have hSub : P (monomialFeatureLift (gaugeOrthantPowers p) u) - w =
        (gaugeOrthantRead sgn (monomialFeatureLift (gaugeOrthantPowers p) u)).1 :=
      add_sub_cancel_left w _
    rw [hSub]
    exact gaugePowerFeatures_orthant p sgn u hu
  -- Keep the finite collection and project each piece by the same analytic map.
  let all := Finset.univ.biUnion fun c : charts ↦ (images c).image (Set.image P)
  refine ⟨V, hV, hVZero, all, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hc
    exact (hImg c t ht).image P hP fun z _ ↦ congrArg Real.toEReal (hGap z)
  · intro s hs
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hc
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ g hg
    have hConsistent (z) (hz : z ∈ t) := hTest z (hInside c c.2 (hSubset c t ht hz))
    rw [hConsistent x hx, hConsistent y hy]
    exact hSigns c t ht x hx y hy ⟨g, hg⟩
  · intro u hu hNonneg hPos
    obtain ⟨c, hc, y, hy, hEq⟩ := hCover u hu hNonneg
    have hVal : test none (c.coordinates (monomialFeatureLift c.powers y)) = u.2 none :=
      congrArg gap hEq
    have hPos' : 0 < test none (c.coordinates (monomialFeatureLift c.powers y)) :=
      hVal.symm ▸ hPos
    obtain ⟨t, ht, hMem⟩ := hPositive ⟨c, hc⟩ y hy hPos'
    exact ⟨P '' t, Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩, ⟨_, hMem, congrArg P hEq⟩⟩

/-- The normalization step covers a neighborhood's
positive levels by constant-sign images of positive monomial faces. -/
private lemma existsLocalFiniteFeatureSignImages {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p)
    {w : GaugeLevelPoint ι} (hZero : gaugeLevelGap w = 0)
    (tests : Finset (GaugeLevelPoint ι × GaugePowerPoint ι → ℝ))
    (hAnalytic : ∀ g ∈ tests, AnalyticAt ℝ g 0) :
    ∃ U : Set (GaugeLevelPoint ι), IsOpen U ∧ w ∈ U ∧
      ∃ images : Finset (Set (GaugeLevelPoint ι)),
        (∀ s ∈ images, KurdykaLojasiewicz.IsFiniteFeatureLevelImage (fun v ↦ (gaugeLevelGap v : EReal)) s) ∧
        (∀ s ∈ images, ∀ x ∈ s, ∀ y ∈ s, ∀ g ∈ tests,
          SignType.sign (g (gaugePowerFeatures p (x - w))) =
            SignType.sign (g (gaugePowerFeatures p (y - w)))) ∧
        ∀ y ∈ U, 0 < gaugeLevelGap y → ∃ s ∈ images, y ∈ s := by
  classical
  -- The standalone ratio-support import is unavailable. Keep
  -- the orthant and face interfaces in the target and isolate normalization.
  obtain ⟨hCenter, param, hParam, hParamZero, hReconstruct⟩ :=
    existsGaugeOrthantParameters (ι := ι) hp
  have hAt (sgn : (ι ⊕ Bool) → Bool) :=
    existsOrthantGaugeSignImages hp hZero tests hAnalytic sgn hCenter
  choose V hV hVZero images hImage hSign hCover using hAt
  -- One neighborhood works for all signed orthants, with no choice of sign needed yet.
  let shift (y : GaugeLevelPoint ι) := param (y - w)
  have hShift : Continuous shift := hParam.comp (continuous_id.sub continuous_const)
  let U := shift ⁻¹' ⋂ sgn, V sgn
  have hU : IsOpen U := (isOpen_iInter_of_finite hV).preimage hShift
  have hwU : w ∈ U := by
    refine Set.mem_iInter.mpr fun sgn ↦ ?_
    simpa only [shift, sub_self, hParamZero] using hVZero sgn
  let all := Finset.univ.biUnion images
  refine ⟨U, hU, hwU, all, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨sgn, _, hsgn⟩ := Finset.mem_biUnion.mp hs
    exact hImage sgn s hsgn
  · intro s hs
    obtain ⟨sgn, _, hsgn⟩ := Finset.mem_biUnion.mp hs
    exact hSign sgn s hsgn
  · -- Recover a signed representative of the physical point and use its cover.
    intro y hy hPos
    obtain ⟨hNonneg, sgn, hRec⟩ := hReconstruct (y - w)
    have hRaw := congrArg Prod.fst hRec
    have hLevel : (shift y).2 none = gaugeLevelGap y := by
      have hGap := congrArg gaugeLevelGap hRaw
      exact hGap.trans (sub_eq_self.mpr hZero)
    obtain ⟨s, hs, hyS⟩ := hCover sgn (shift y) (Set.mem_iInter.mp hy sgn) hNonneg
      (hLevel.symm ▸ hPos)
    have hSame : w + (gaugeOrthantRead sgn
        (monomialFeatureLift (gaugeOrthantPowers p) (shift y))).1 = y :=
      (congrArg (w + ·) hRaw).trans (add_sub_cancel _ _)
    exact ⟨s, Finset.mem_biUnion.mpr ⟨sgn, Finset.mem_univ _, hs⟩, hSame ▸ hyS⟩

/-- The positive gap region has a local cover by
bounded-speed monomial charts on which every power-feature test has constant sign. -/
private lemma existsLocalPowerFeatureSignCharts {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p)
    {w : GaugeLevelPoint ι} (hZero : gaugeLevelGap w = 0)
    (tests : Finset (GaugeLevelPoint ι × GaugePowerPoint ι → ℝ))
    (hAnalytic : ∀ g ∈ tests, AnalyticAt ℝ g 0) :
    ∃ U : Set (GaugeLevelPoint ι), IsOpen U ∧ w ∈ U ∧
      ∃ cs : Finset (KurdykaLojasiewicz.MonomialLevelChart (fun v : GaugeLevelPoint ι ↦ (gaugeLevelGap v : EReal)) 0),
        (∀ c ∈ cs, ∀ x ∈ c.primal '' c.domain, ∀ y ∈ c.primal '' c.domain, ∀ g ∈ tests,
          SignType.sign (g (gaugePowerFeatures p (x - w))) =
            SignType.sign (g (gaugePowerFeatures p (y - w)))) ∧
        ∀ y ∈ U, 0 < gaugeLevelGap y → ∃ c ∈ cs, y ∈ c.primal '' c.domain := by
  classical
  obtain ⟨U, hU, hw, images, hImage, hSign, hCover⟩ :=
    existsLocalFiniteFeatureSignImages hp hZero tests hAnalytic
  -- Choose a bounded-speed chart for each image, keeping sign and coverage on the images.
  choose chart hChart using fun s : images ↦ (hImage s.1 s.2).existsMonomialLevelChart
  refine ⟨U, hU, hw, Finset.univ.image chart, ?_, ?_⟩
  · intro c hc x hx y hy g hg
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
    rw [hChart s] at hx hy
    exact hSign s.1 s.2 x hx y hy g hg
  · intro y hy hPos
    obtain ⟨s, hs, hys⟩ := hCover y hy hPos
    let image : images := ⟨s, hs⟩
    refine ⟨chart image, Finset.mem_image_of_mem _ (Finset.mem_univ image), ?_⟩
    rwa [hChart image]

/-- A region given by analytic signs of the finite power
features has a local bounded-speed monomial cover for its positive gap coordinate. -/
private lemma existsLocalPowerFeatureGapCharts {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p)
    {w : GaugeLevelPoint ι} (hZero : gaugeLevelGap w = 0) {S : Set (GaugeLevelPoint ι)}
    (hS : w ∈ closure S) (hPositive : ∀ y ∈ S, 0 < gaugeLevelGap y)
    (tests : Finset (GaugeLevelPoint ι × GaugePowerPoint ι → ℝ))
    (hAnalytic : ∀ g ∈ tests, AnalyticAt ℝ g 0)
    (hSigns : ∀ x y, (∀ g ∈ tests,
      SignType.sign (g (gaugePowerFeatures p (x - w))) =
        SignType.sign (g (gaugePowerFeatures p (y - w)))) → (x ∈ S ↔ y ∈ S)) :
    ∃ U : Set (GaugeLevelPoint ι), IsOpen U ∧ w ∈ U ∧
      ∃ cs : Finset (KurdykaLojasiewicz.MonomialLevelChart (fun v : GaugeLevelPoint ι ↦ (gaugeLevelGap v : EReal)) 0),
        (∀ c ∈ cs, Set.MapsTo c.primal c.domain S) ∧
        ∀ y ∈ S ∩ U, ∃ c ∈ cs, y ∈ c.primal '' c.domain := by
  classical
  obtain ⟨U, hOpen, hw, charts, hConst, hCover⟩ :=
    existsLocalPowerFeatureSignCharts hp hZero tests hAnalytic
  -- A chart belongs to the selected region as soon as its image meets it.
  let selected := charts.filter fun c ↦ ∃ y ∈ c.primal '' c.domain, y ∈ S
  refine ⟨U, hOpen, hw, selected, ?_, ?_⟩
  · intro chart hChart x hx
    obtain ⟨hMember, y, hy, hyS⟩ := Finset.mem_filter.mp hChart
    exact (hSigns (chart.primal x) y (hConst chart hMember _ ⟨x, hx, rfl⟩ _ hy)).mpr hyS
  · intro y hy
    obtain ⟨chart, hMember, hyImage⟩ := hCover y hy.2 (hPositive y hy.1)
    exact ⟨chart, Finset.mem_filter.mpr ⟨hMember, y, hyImage, hy.1⟩, hyImage⟩

/-- At each zero-gap boundary point, the positive guarded
levels have a local finite cover by bounded-speed monomial gap charts. -/
private lemma existsLocalGuardedGapCharts {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    {l : κ → ι} {r : ν → ι} {p weight base : ℝ} (hp : 0 < p)
    {L R : WithTop ℝ} {J : Finset ι} {f H : (ι → ℝ) → WithTop ℝ}
    (hf : Function.isSemialgebraic f) (hH : Function.isSemialgebraic H)
    {w : GaugeLevelPoint ι} (hw : w ∈ closure (guardedGaugeLevels l r p weight base L R J f H))
    (hZero : gaugeLevelGap w = 0) :
    ∃ U : Set (GaugeLevelPoint ι), IsOpen U ∧ w ∈ U ∧
      ∃ cs : Finset (KurdykaLojasiewicz.MonomialLevelChart (fun v : GaugeLevelPoint ι ↦ (gaugeLevelGap v : EReal)) 0),
        (∀ c ∈ cs, Set.MapsTo c.primal c.domain (guardedGaugeLevels l r p weight base L R J f H)) ∧
        ∀ y ∈ guardedGaugeLevels l r p weight base L R J f H ∩ U,
          ∃ c ∈ cs, y ∈ c.primal '' c.domain := by
  classical
  -- Work on independent, finitely many real power features.
  -- Ordinary analytic inversion suffices there; no mixed-series implicit algebra is needed.
  let recenter := recenteredGaugeFeatures p w
  obtain ⟨tests, hAnalytic, hSigns⟩ :=
    guardedLevelTests_hasAnalyticSigns l r weight base L R J hf hH (recenter 0)
  have hRecenter := analyticAtRecenteredGaugeFeatures p w
  -- Normalization sees only signs of analytic tests pulled back by centered features.
  have hPos (z : GaugeLevelPoint ι) (hz : z ∈ guardedGaugeLevels l r p weight base L R J f H) :
      0 < gaugeLevelGap z := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ht⟩ := hz
    exact ht
  refine existsLocalPowerFeatureGapCharts hp hZero hw hPos
    (tests.image (fun g ↦ g ∘ recenter)) ?_ ?_
  · intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hg
    exact (hAnalytic g₀ hg₀).comp hRecenter
  · intro x y hxy
    have hEval (z : GaugeLevelPoint ι) : recenter (gaugePowerFeatures p (z - w)) =
        gaugePowerFeatures p z := by
      exact (recenteredGaugeFeatures_apply p w (z - w)).trans
        (congrArg (gaugePowerFeatures p) ((add_comm w (z - w)).trans (sub_add_cancel z w)))
    have hSame : ∀ g ∈ tests, SignType.sign (g (gaugePowerFeatures p x)) =
        SignType.sign (g (gaugePowerFeatures p y)) := by
      intro g hg
      simpa only [Function.comp_apply, hEval] using
        hxy (g ∘ recenter) (Finset.mem_image_of_mem _ hg)
    exact (guardedLevelTests_absPower_iff l r p weight base L R J f H x).symm.trans
      ((hSigns hSame).trans (guardedLevelTests_absPower_iff l r p weight base L R J f H y))

/-- An objective has a power Kurdyka–Łojasiewicz desingularizer at any point with a
nonempty limiting subdifferential if its charted finite graph is given by two lower
semicontinuous semialgebraic summands, a nonnegative weighted ℓᵖ gauge with
`p > 0`, and the stated gauge and coordinate guards. -/
lemma KurdykaLojasiewicz.atWith_of_guarded_gauge_graph {ι κ ν E : Type*}
    [Fintype ι] [Fintype κ] [Fintype ν] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (chart : (ι → ℝ) ≃L[ℝ] E) {F : E → WithTop ℝ} {z₀ : E}
    (hz₀ : (Subdifferential.limitingOnDomain F z₀).Nonempty)
    (l : κ → ι) (r : ν → ι) {p weight : ℝ} (hp : 0 < p) (hw : 0 ≤ weight)
    (L R : WithTop ℝ) (J : Finset ι) {f H : (ι → ℝ) → WithTop ℝ}
    (hf : Function.isSemialgebraic f) (hH : Function.isSemialgebraic H)
    (hfLsc : LowerSemicontinuous f) (hHLsc : LowerSemicontinuous H)
    (hGraph : ∀ x (s : ℝ), F (chart x) = (s : WithTop ℝ) ↔
      (↑(PiLp.coordinateGauge l p x) : WithTop ℝ) ≤ L ∧
      (↑(PiLp.coordinateGauge r p x) : WithTop ℝ) ≤ R ∧ (∀ i ∈ J, 0 ≤ x i) ∧
      f x + (↑(weight * PiLp.coordinateGauge r p x) : WithTop ℝ) + H x = ↑s) :
    ∃ c θ : ℝ, 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧
      KurdykaLojasiewicz.AtWith (WithBot.some ∘ F) z₀ (fun s ↦ c * Real.rpow s (1 - θ)) := by
  classical
  -- A compact ball in the raw coordinates encloses the pullback of the level window.
  let K := Metric.closedBall (chart.symm z₀) 1
  let base := (((WithBot.some ∘ F : E → EReal) z₀).toReal)
  obtain ⟨T, hT, hTS, hLift⟩ := existsCompactGuardedLevelLift (base := base) hp hw
    (isCompact_closedBall (chart.symm z₀) 1) (hfLsc.lowerSemicontinuousOn K)
    (hHLsc.lowerSemicontinuousOn K)
    (l := l) (r := r) (L := L) (R := R) (J := J)
  let S := guardedGaugeLevels l r p weight base L R J f H
  let C := {c : KurdykaLojasiewicz.MonomialLevelChart (fun v : GaugeLevelPoint ι ↦ (gaugeLevelGap v : EReal)) 0 //
    Set.MapsTo c.primal c.domain S}
  let image (c : C) := c.val.primal '' c.val.domain
  have hLocal (w : GaugeLevelPoint ι) (hwT : w ∈ closure T) (hZero : gaugeLevelGap w = 0) :
      ∃ U : Set (GaugeLevelPoint ι), IsOpen U ∧ w ∈ U ∧
        ∃ cs : Finset C, ∀ y ∈ T ∩ U, ∃ c ∈ cs, y ∈ image c := by
    obtain ⟨U, hU, hwU, cs, hMaps, hCover⟩ := existsLocalGuardedGapCharts hp hf hH
      (closure_mono hTS hwT) hZero
    let attach (c : cs) : C := ⟨c.val, hMaps c.val c.property⟩
    refine ⟨U, hU, hwU, cs.attach.image attach, fun y hy ↦ ?_⟩
    obtain ⟨c, hc, hyC⟩ := hCover y ⟨hTS hy.1, hy.2⟩
    exact ⟨attach ⟨c, hc⟩, Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩, hyC⟩
  have hGap : Continuous (gaugeLevelGap : GaugeLevelPoint ι → ℝ) := continuous_snd.comp continuous_fst
  obtain ⟨cs, η, hη, hCover⟩ := existsFiniteChartsNearZero hT subset_closure hGap image hLocal
  -- Project the charts to the primal space using the finite-graph equation.
  let P : GaugeLevelPoint ι →L[ℝ] E := chart.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ _ _))
  have hLevel (w : GaugeLevelPoint ι) (hwS : w ∈ S) :
      (WithBot.some ∘ F : E → EReal) (P w) = ((base + gaugeLevelGap w : ℝ) : EReal) := by
    rcases w with ⟨⟨x, t⟩, a, b, u, v⟩
    obtain ⟨rfl, rfl, ha, hb, hg, hl, hr, hj, _⟩ := (mem_guardedGaugeLevels_iff hp).mp hwS
    have hVal : f x + (↑(weight * PiLp.coordinateGauge r p x) : WithTop ℝ) + H x = ↑(base + t) := by
      rw [ha, hb, ← WithTop.coe_add, ← WithTop.coe_add, hg]
    exact congrArg WithBot.some ((hGraph x _).mpr ⟨hl, hr, hj, hVal⟩)
  let charts (c : cs) := c.val.val.project P hLevel c.val.property
  have hCharts (c : cs) := c.val.val.project_image P hLevel c.val.property
  let V := chart.symm ⁻¹' Metric.ball (chart.symm z₀) 1
  have hV : IsOpen V := Metric.isOpen_ball.preimage chart.symm.continuous
  have hzV : z₀ ∈ V := Metric.mem_ball_self zero_lt_one
  refine KurdykaLojasiewicz.atWith_of_monomial_level_cover hz₀ hV hzV (lt_min zero_lt_one hη) charts ?_
  intro y hy t ht htSmall hValue
  let x := chart.symm y
  have hx : x ∈ K := Metric.ball_subset_closedBall hy
  have hVal : F (chart x) = ↑(base + t) := by
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨hl, hr, hj, hs⟩ := (hGraph x _).mp hVal
  obtain ⟨w, hwT, hwPair⟩ := hLift x hx t ⟨ht, htSmall.trans_le (min_le_left ..)⟩ hl hr hj hs
  have hwGap : gaugeLevelGap w = t := congrArg Prod.snd hwPair
  have hwPrimal : P w = y := (congrArg (fun q : (ι → ℝ) × ℝ ↦ chart q.1) hwPair).trans
    (chart.apply_symm_apply y)
  have hwSmall : |gaugeLevelGap w| < η := by
    rw [hwGap, abs_of_pos ht]
    exact htSmall.trans_le (min_le_right ..)
  obtain ⟨c, hc, hwImage⟩ := hCover w hwT hwSmall
  exact ⟨⟨c, hc⟩, hCharts ⟨c, hc⟩ ▸ ⟨w, hwImage, hwPrimal⟩⟩

/-- The continuous linear coordinate map from a raw tuple
to the Euclidean product with its ℓ² norm. -/
private noncomputable def rawEuclideanSumChart {ι κ : Type*} [Fintype ι] [Fintype κ] :
    (Sum ι κ → ℝ) ≃L[ℝ] WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Sum ι κ ↦ ℝ)).symm.trans
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Sum ι κ ↦ ℝ)).toContinuousLinearEquiv

/-- The linear coordinate map agrees with the Euclidean sum chart. -/
private lemma rawEuclideanSumChart_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : Sum ι κ → ℝ) : rawEuclideanSumChart x =
      PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Sum ι κ ↦ ℝ) (WithLp.toLp 2 x) := by
  -- The first leg equips the tuple with its Euclidean norm without changing coordinates.
  rfl

/-- Lower semicontinuity pulls back to the selected Euclidean block. -/
private lemma lowerSemicontinuousSelectBlock {ι κ : Type*} [Fintype κ]
    {f : EuclideanSpace ℝ κ → WithTop ℝ} (hf : LowerSemicontinuous f) (e : κ → ι) :
    LowerSemicontinuous (fun x : ι → ℝ ↦ f (WithLp.toLp 2 (x ∘ e))) := by
  -- Coordinate selection is continuous for the product topology.
  have hSelect : Continuous (fun x : ι → ℝ ↦ x ∘ e) :=
    continuous_pi fun i ↦ continuous_apply (e i)
  exact hf.comp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ↦ ℝ)).symm.continuous.comp hSelect)

/-- Adding a nonnegative weighted ℓᵖ penalty on `y` to the lower semicontinuous
semialgebraic summands gives a power Kurdyka–Łojasiewicz desingularizer for positive
irrational `p` wherever the limiting subdifferential is nonempty. -/
theorem KurdykaLojasiewicz.atLpPenalty {m n : ℕ} (p : ℝ) (hp : 0 < p)
    (hIrrational : Irrational p) (weight : ℝ) (hWeight : 0 ≤ weight)
    (f : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (H : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (hfLsc : LowerSemicontinuous f) (hHLsc : LowerSemicontinuous H)
    (hfSemialgebraic : Function.isSemialgebraic (f ∘ WithLp.toLp 2))
    (hHSemialgebraic : Function.isSemialgebraic (fun point : Sum (Fin m) (Fin n) → ℝ ↦
      H (EuclideanSpace.sumEquivProd (WithLp.toLp 2 point))))
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) :
    let Ψ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) → WithTop ℝ :=
      fun z ↦
        let (x, y) := z.ofLp
        f x + ((weight * ‖WithLp.toLp (ENNReal.ofReal p) y.ofLp‖ : ℝ) : WithTop ℝ) + H (x, y)
    (Subdifferential.limitingOnDomain Ψ z₀).Nonempty →
      ∃ c θ : ℝ, 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧
        KurdykaLojasiewicz.AtWith (WithBot.some ∘ Ψ) z₀ (fun s ↦ c * Real.rpow s (1 - θ)) := by
  intro Ψ hz₀
  -- In the sum coordinates, the finite graph is given by two finite values and a real penalty.
  let chart := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Sum (Fin m) (Fin n) ↦ ℝ)
  have hGraph (x : Sum (Fin m) (Fin n) → ℝ) (r : ℝ) :
      Ψ (chart (WithLp.toLp 2 x)) = (r : WithTop ℝ) ↔
        ∃ a b : ℝ, f (WithLp.toLp 2 (x ∘ Sum.inl)) = ↑a ∧
          H (EuclideanSpace.sumEquivProd (WithLp.toLp 2 x)) = ↑b ∧
          r = a + weight * (∑ i : Fin n, |x (Sum.inr i)| ^ p) ^ (1 / p) + b := by
    have hObj : Ψ (chart (WithLp.toLp 2 x)) =
        f (WithLp.toLp 2 (x ∘ Sum.inl)) +
          (↑(weight * ‖WithLp.toLp (ENNReal.ofReal p) (x ∘ Sum.inr)‖) : WithTop ℝ) +
          H (EuclideanSpace.sumEquivProd (WithLp.toLp 2 x)) := by
      have hBlocks := euclideanSumChart_ofLp x
      have hProd := (euclideanSumChart_eq_sumEquivProd x).symm.trans hBlocks
      simp only [Ψ, chart, hBlocks, hProd, WithLp.ofLp_toLp]
    rw [hObj, WithLp.norm_toLp_ofReal_eq_sum_abs_rpow p hp, addPenalty_eq_coe_iff]
    rfl
  -- Use the guarded finite level graph, not quantified definable arcs.
  have hF := Function.isSemialgebraic_comp_coordinates hfSemialgebraic (Sum.inl : Fin m → Fin m ⊕ Fin n)
  have hFLsc := lowerSemicontinuousSelectBlock hfLsc (Sum.inl : Fin m → Fin m ⊕ Fin n)
  have hHLsc' := hHLsc.comp ((EuclideanSpace.sumEquivProd.continuous).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ⊕ Fin n ↦ ℝ)).symm.continuous)
  refine KurdykaLojasiewicz.atWith_of_guarded_gauge_graph rawEuclideanSumChart hz₀ Sum.inl Sum.inr hp hWeight
    ⊤ ⊤ ∅ hF hHSemialgebraic hFLsc hHLsc' ?_
  intro x s
  simpa only [rawEuclideanSumChart_apply, chart, Function.comp_apply, le_top, true_and,
    Finset.notMem_empty, false_implies, implies_true, PiLp.coordinateGauge, addPenalty_eq_coe_iff]
    using hGraph x s

/-- Adding the indicator of a closed ℓᵖ ball on `y` with nonnegative radius to the
lower semicontinuous semialgebraic summands gives a power Kurdyka–Łojasiewicz
desingularizer for positive irrational `p` wherever the limiting subdifferential is
nonempty. -/
theorem KurdykaLojasiewicz.atLpBall {m n : ℕ} (p : ℝ) (hp : 0 < p)
    (hIrrational : Irrational p) (α : ℝ) (hα : 0 ≤ α)
    (f : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (H : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (hfLsc : LowerSemicontinuous f) (hHLsc : LowerSemicontinuous H)
    (hfSemialgebraic : Function.isSemialgebraic (f ∘ WithLp.toLp 2))
    (hHSemialgebraic : Function.isSemialgebraic (fun point : Sum (Fin m) (Fin n) → ℝ ↦
      H (EuclideanSpace.sumEquivProd (WithLp.toLp 2 point))))
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) :
    let B : Set (EuclideanSpace ℝ (Fin n)) := {y | ‖WithLp.toLp (ENNReal.ofReal p) y.ofLp‖ ≤ α}
    let Ψ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) → WithTop ℝ :=
      fun z ↦
        let (x, y) := z.ofLp
        f x + B.indicatorTop y + H (x, y)
    (Subdifferential.limitingOnDomain Ψ z₀).Nonempty →
      ∃ c θ : ℝ, 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧
        KurdykaLojasiewicz.AtWith (WithBot.some ∘ Ψ) z₀ (fun s ↦ c * Real.rpow s (1 - θ)) := by
  intro B Ψ hz₀
  -- Restrict the finite graph of the sum to the gauge inequality in the second block.
  let chart := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Sum (Fin m) (Fin n) ↦ ℝ)
  have hGraph (x : Sum (Fin m) (Fin n) → ℝ) (r : ℝ) :
      Ψ (chart (WithLp.toLp 2 x)) = (r : WithTop ℝ) ↔
        (∑ i : Fin n, |x (Sum.inr i)| ^ p) ^ (1 / p) ≤ α ∧
          f (WithLp.toLp 2 (x ∘ Sum.inl)) +
            H (EuclideanSpace.sumEquivProd (WithLp.toLp 2 x)) = (r : WithTop ℝ) := by
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (x ∘ Sum.inr)
    have hObj : Ψ (chart (WithLp.toLp 2 x)) =
        (f (WithLp.toLp 2 (x ∘ Sum.inl)) + H (EuclideanSpace.sumEquivProd (WithLp.toLp 2 x))) +
          B.indicatorTop y := by
      have hBlocks := euclideanSumChart_ofLp x
      have hProd := (euclideanSumChart_eq_sumEquivProd x).symm.trans hBlocks
      simp only [Ψ, chart, hBlocks, hProd, y]
      rw [add_right_comm]
    have hMem : y ∈ B ↔ (∑ i : Fin n, |x (Sum.inr i)| ^ p) ^ (1 / p) ≤ α := by
      simp only [B, y, Set.mem_ofPred_eq, WithLp.norm_toLp_ofReal_eq_sum_abs_rpow _ hp,
        Real.rpow_eq_pow, Function.comp_apply]
    rw [hObj, addIndicator_eq_coe_iff, hMem]
  -- Use zero penalty and impose the gauge bound on the right block only.
  have hF := Function.isSemialgebraic_comp_coordinates hfSemialgebraic (Sum.inl : Fin m → Fin m ⊕ Fin n)
  have hFLsc := lowerSemicontinuousSelectBlock hfLsc (Sum.inl : Fin m → Fin m ⊕ Fin n)
  have hHLsc' := hHLsc.comp ((EuclideanSpace.sumEquivProd.continuous).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ⊕ Fin n ↦ ℝ)).symm.continuous)
  refine KurdykaLojasiewicz.atWith_of_guarded_gauge_graph rawEuclideanSumChart hz₀ Sum.inl Sum.inr hp le_rfl
    ⊤ ↑α ∅ hF hHSemialgebraic hFLsc hHLsc' ?_
  intro x s
  simpa only [rawEuclideanSumChart_apply, chart, Function.comp_apply, le_top, true_and,
    WithTop.coe_le_coe, Finset.notMem_empty, false_implies, implies_true, PiLp.coordinateGauge,
    zero_mul, WithTop.coe_zero, add_zero]
    using hGraph x s

/-- A lower semicontinuous semialgebraic objective constrained to closed ℓᵖ balls of
the same nonnegative radius on both blocks and to coordinatewise nonnegativity on
`y` has a power Kurdyka–Łojasiewicz desingularizer for positive irrational `p`
wherever the limiting subdifferential is nonempty. -/
theorem KurdykaLojasiewicz.atNonnegLpBalls {m n : ℕ} (p : ℝ) (hp : 0 < p)
    (hIrrational : Irrational p) (α : ℝ) (hα : 0 ≤ α)
    (H : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (hHLsc : LowerSemicontinuous H)
    (hHSemialgebraic : Function.isSemialgebraic (fun point : Sum (Fin m) (Fin n) → ℝ ↦
      H (EuclideanSpace.sumEquivProd (WithLp.toLp 2 point))))
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) :
    let B : Set (EuclideanSpace ℝ (Fin m)) := {x | ‖WithLp.toLp (ENNReal.ofReal p) x.ofLp‖ ≤ α}
    let C : Set (EuclideanSpace ℝ (Fin n)) :=
      {y | ‖WithLp.toLp (ENNReal.ofReal p) y.ofLp‖ ≤ α ∧ ∀ i, 0 ≤ y i}
    let Ψ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) → WithTop ℝ :=
      fun z ↦
        let (x, y) := z.ofLp
        B.indicatorTop x + C.indicatorTop y + H (x, y)
    (Subdifferential.limitingOnDomain Ψ z₀).Nonempty →
      ∃ c θ : ℝ, 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧
        KurdykaLojasiewicz.AtWith (WithBot.some ∘ Ψ) z₀ (fun s ↦ c * Real.rpow s (1 - θ)) := by
  intro B C Ψ hz₀
  -- Both indicators reduce to restrictions on the finite graph of `H`.
  let chart := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Sum (Fin m) (Fin n) ↦ ℝ)
  have hGraph (x : Sum (Fin m) (Fin n) → ℝ) (r : ℝ) :
      Ψ (chart (WithLp.toLp 2 x)) = (r : WithTop ℝ) ↔
        ((∑ i : Fin m, |x (Sum.inl i)| ^ p) ^ (1 / p) ≤ α) ∧
          (((∑ i : Fin n, |x (Sum.inr i)| ^ p) ^ (1 / p) ≤ α) ∧
            ∀ i : Fin n, 0 ≤ x (Sum.inr i)) ∧
          H (EuclideanSpace.sumEquivProd (WithLp.toLp 2 x)) = ↑r := by
    let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (x ∘ Sum.inl)
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (x ∘ Sum.inr)
    have hObj : Ψ (chart (WithLp.toLp 2 x)) =
        (H (EuclideanSpace.sumEquivProd (WithLp.toLp 2 x)) + C.indicatorTop v) +
          B.indicatorTop u := by
      have hBlocks := euclideanSumChart_ofLp x
      have hProd := (euclideanSumChart_eq_sumEquivProd x).symm.trans hBlocks
      simp only [Ψ, chart, hBlocks, hProd, u, v]
      ac_rfl
    have hMemB : u ∈ B ↔ (∑ i : Fin m, |x (Sum.inl i)| ^ p) ^ (1 / p) ≤ α := by
      simp only [B, u, Set.mem_ofPred_eq, WithLp.norm_toLp_ofReal_eq_sum_abs_rpow _ hp,
        Real.rpow_eq_pow, Function.comp_apply]
    have hMemC : v ∈ C ↔ (∑ i : Fin n, |x (Sum.inr i)| ^ p) ^ (1 / p) ≤ α ∧
        ∀ i : Fin n, 0 ≤ x (Sum.inr i) := by
      simp only [C, v, Set.mem_ofPred_eq, WithLp.norm_toLp_ofReal_eq_sum_abs_rpow _ hp,
        Real.rpow_eq_pow, Function.comp_apply]
    rw [hObj, addIndicator_eq_coe_iff, addIndicator_eq_coe_iff, hMemB, hMemC]
  -- Keep both gauge bounds and take the coordinate half-spaces from the right block.
  let J : Finset (Fin m ⊕ Fin n) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hJ (x : Fin m ⊕ Fin n → ℝ) : (∀ i ∈ J, 0 ≤ x i) ↔ ∀ i : Fin n, 0 ≤ x (Sum.inr i) := by
    simp only [J, Finset.forall_mem_map, Finset.mem_univ, true_implies, Function.Embedding.coeFn_mk]
  have hF : Function.isSemialgebraic (fun _ : Fin m ⊕ Fin n → ℝ ↦ (0 : WithTop ℝ)) := by
    simpa only [map_zero, WithTop.coe_zero] using
      Function.isSemialgebraic_eval (0 : MvPolynomial (Fin m ⊕ Fin n) ℝ)
  have hHLsc' := hHLsc.comp ((EuclideanSpace.sumEquivProd.continuous).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ⊕ Fin n ↦ ℝ)).symm.continuous)
  refine KurdykaLojasiewicz.atWith_of_guarded_gauge_graph rawEuclideanSumChart hz₀ Sum.inl Sum.inr hp le_rfl
    ↑α ↑α J hF hHSemialgebraic lowerSemicontinuous_const hHLsc' ?_
  intro x s
  simpa only [rawEuclideanSumChart_apply, chart, WithTop.coe_le_coe, hJ, PiLp.coordinateGauge,
    zero_mul, WithTop.coe_zero, zero_add, and_assoc] using hGraph x s
