/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Modification.Holder
public import ReasLib.Probability.Process.KolmogorovChentsov
public import ReasLib.Topology.MetricSpace.Holder
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A global Kolmogorov–Chentsov modification

For a real process on nonnegative time with a Kolmogorov moment bound on every
finite interval, one modification has locally Hölder paths for all positive
orders `γ` supported by those bounds. An order is supported when each horizon
admits a bound with `γ < β / α`, and the moment parameters may vary with the
horizon. The construction patches a countable family of finite-interval versions.
On any fixed interval with an admissible exponent, a deterministic Hölder
constant bounds the modified paths there with probability at least `1 - ε`
for any `ε > 0`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

universe u

variable {Ω : Type u} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The type of strictly positive rational exponents. -/
public abbrev PositiveRatExponent := {q : ℚ // 0 < q}

/-- A positive rational exponent has nonnegative real coercion. -/
private lemma positiveRatExponent_nonneg (q : PositiveRatExponent) : 0 ≤ (q.1 : ℝ) := by
  exact le_of_lt <| by exact_mod_cast q.2

/-- Interpret a positive rational exponent as an element of `ℝ≥0`. -/
@[expose] public def positiveRatExponent (q : PositiveRatExponent) : ℝ≥0 :=
  ⟨q.1, by as_aux_lemma => exact positiveRatExponent_nonneg q⟩

/-- A positive rational exponent remains strictly positive as a nonnegative real. -/
public lemma positiveRatExponent_pos (q : PositiveRatExponent) : 0 < positiveRatExponent q := by
  change (0 : ℝ) < (q.1 : ℝ)
  exact_mod_cast q.2

namespace ProbabilityTheory

/-- A witness slot records an integer horizon, a positive rational
exponent, and finite-horizon Kolmogorov data for that exponent. -/
private def WitnessSlot (μ : Measure Ω) (X : NNReal → Ω → ℝ) : Type :=
  {iq : ℕ × PositiveRatExponent //
    ∃ α β C : ℝ≥0,
      IsKolmogorovProcessOnIcc μ X iq.1 α β C ∧ ((positiveRatExponent iq.2 : ℝ)) < β / α}

/-- The patched family is indexed by the baseline integer horizons and
the admissible witness slots. -/
private abbrev FamilyIndex (μ : Measure Ω) (X : NNReal → Ω → ℝ) := Sum ℕ (WitnessSlot μ X)

/-- Admissible witness slots form a countable type. -/
private instance witnessSlotCountable {X : NNReal → Ω → ℝ} : Countable (WitnessSlot μ X) := by
  classical
  change Countable {iq : ℕ × PositiveRatExponent //
    ∃ α β C : ℝ≥0,
      IsKolmogorovProcessOnIcc μ X iq.1 α β C ∧ ((positiveRatExponent iq.2 : ℝ)) < β / α}
  infer_instance

/-- Each family index carries the finite interval on which its version is
defined. -/
private def familyHorizon {X : NNReal → Ω → ℝ} : FamilyIndex μ X → NNReal :=
  Sum.elim (fun n ↦ n) (fun w ↦ w.1.1)

/-- Each family index carries the Hölder exponent of its associated
version. -/
private def familyExponent {X : NNReal → Ω → ℝ} (rBase : ℕ → ℝ≥0) :
    FamilyIndex μ X → ℝ≥0 :=
  Sum.elim rBase (fun w ↦ positiveRatExponent w.1.2)

/-- Evaluate the baseline or witness version attached to a family index.
-/
private def familyVersion {X : NNReal → Ω → ℝ}
    (YBase : ℕ → NNReal → Ω → ℝ)
    (YWitness : WitnessSlot μ X → NNReal → Ω → ℝ) :
    FamilyIndex μ X → NNReal → Ω → ℝ :=
  Sum.elim YBase YWitness

/-- The integer family member used to define the global patched version at
time `t`. -/
private def baseIndexOf {X : NNReal → Ω → ℝ} (t : NNReal) : FamilyIndex μ X :=
  Sum.inl (Nat.ceil (t : ℝ))

/-- The global process obtained by patching the baseline family outside a
master null set. -/
private def patchedProcess {X : NNReal → Ω → ℝ}
    (YBase : ℕ → NNReal → Ω → ℝ)
    (YWitness : WitnessSlot μ X → NNReal → Ω → ℝ)
    (N : Set Ω) :
    NNReal → Ω → ℝ :=
  fun t ω ↦
    @ite ℝ (ω ∈ N) (Classical.propDecidable _) 0
      (familyVersion (μ := μ) (X := X) YBase YWitness (baseIndexOf (μ := μ) (X := X) t) t ω)

/-- Integer-horizon Hölder versions and versions for each admissible rational exponent,
with fixed-time almost-sure equality and pathwise Hölder bounds on their intervals. -/
private structure HolderFamiliesData (μ : Measure Ω) (X : NNReal → Ω → ℝ) where
  rBase : ℕ → ℝ≥0
  YBase : ℕ → NNReal → Ω → ℝ
  YWitness : WitnessSlot μ X → NNReal → Ω → ℝ
  hrBasePos : ∀ n : ℕ, 0 < rBase n
  hYBaseMod : ∀ n : ℕ, ∀ t : NNReal, t ≤ n → X t =ᵐ[μ] YBase n t
  hYBaseHolder :
    ∀ n : ℕ, ∀ ω : Ω, ∃ K : ℝ≥0,
      HolderOnWith K (rBase n) (fun t : NNReal ↦ YBase n t ω) (Set.Icc (0 : NNReal) n)
  hYWitnessMod :
    ∀ w : WitnessSlot μ X, ∀ t : NNReal, t ≤ w.1.1 → X t =ᵐ[μ] YWitness w t
  hYWitnessHolder :
    ∀ w : WitnessSlot μ X, ∀ ω : Ω, ∃ K : ℝ≥0,
      HolderOnWith K (positiveRatExponent w.1.2)
        (fun t : NNReal ↦ YWitness w t ω) (Set.Icc (0 : NNReal) w.1.1)

section

variable {X : NNReal → Ω → ℝ}

/-- Evaluate the baseline or witness Hölder version selected by the family index. -/
def HolderFamiliesData.toIndexedVersions (data : HolderFamiliesData μ X) :
    FamilyIndex μ X → NNReal → Ω → ℝ :=
  familyVersion (μ := μ) (X := X) data.YBase data.YWitness

end

/-- Finite-horizon Hölder versions, their common exceptional set, and the laws
of the ceiling-based global modification. -/
private structure PatchedProcessData (μ : Measure Ω) (X : NNReal → Ω → ℝ) where
  rBase : ℕ → ℝ≥0
  YBase : ℕ → NNReal → Ω → ℝ
  YWitness : WitnessSlot μ X → NNReal → Ω → ℝ
  N : Set Ω
  hrBasePos : ∀ n : ℕ, 0 < rBase n
  hYBaseMod : ∀ n : ℕ, ∀ t : NNReal, t ≤ n → X t =ᵐ[μ] YBase n t
  hYBaseHolder :
    ∀ n : ℕ, ∀ ω : Ω, ∃ K : ℝ≥0,
      HolderOnWith K (rBase n) (fun t : NNReal ↦ YBase n t ω) (Set.Icc (0 : NNReal) n)
  hYWitnessHolder :
    ∀ w : WitnessSlot μ X, ∀ ω : Ω, ∃ K : ℝ≥0,
      HolderOnWith K (positiveRatExponent w.1.2)
        (fun t : NNReal ↦ YWitness w t ω) (Set.Icc (0 : NNReal) w.1.1)
  hBaseIndexLe :
    ∀ t : NNReal, t ≤ familyHorizon (μ := μ) (X := X) (baseIndexOf (μ := μ) (X := X) t)
  hNZero : μ N = 0
  hModXtilde : AreModifications μ X (patchedProcess (μ := μ) (X := X) YBase YWitness N)
  hPatch :
    ∀ ⦃ω : Ω⦄, ω ∉ N →
      ∀ i j : FamilyIndex (μ := μ) X, ∀ t : NNReal,
        t ≤ min (familyHorizon (μ := μ) (X := X) i) (familyHorizon (μ := μ) (X := X) j) →
          familyVersion (μ := μ) (X := X) YBase YWitness i t ω =
            familyVersion (μ := μ) (X := X) YBase YWitness j t ω

section

variable {X : NNReal → Ω → ℝ}

/-- Evaluate the global process as zero on the common exceptional set and as the
baseline version at the ceiling of the time index elsewhere. -/
def PatchedProcessData.toProcess (data : PatchedProcessData μ X) : NNReal → Ω → ℝ :=
  patchedProcess (μ := μ) (X := X) data.YBase data.YWitness data.N

end

/-- Finite-horizon Kolmogorov bounds produce a baseline integer family
and a countable admissible rational witness family of Hölder versions. -/
private def HolderFamiliesData.ofBounds
    {X : NNReal → Ω → ℝ}
    (hbound :
      ∀ T : NNReal,
        ∃ α β C : ℝ≥0, IsKolmogorovProcessOnIcc μ X T α β C) :
    HolderFamiliesData (μ := μ) X := by
  classical
  let αBase : ℕ → ℝ≥0 := fun n ↦ Classical.choose (hbound n)
  let βBase : ℕ → ℝ≥0 := fun n ↦ Classical.choose (Classical.choose_spec (hbound n))
  let CBase : ℕ → ℝ≥0 := fun n ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hbound n)))
  have hKolBase :
      ∀ n : ℕ, IsKolmogorovProcessOnIcc μ X n (αBase n) (βBase n) (CBase n) := by
    intro n
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbound n)))
  let rBase : ℕ → ℝ≥0 := fun n ↦ βBase n / (2 * αBase n)
  have hrBasePos : ∀ n : ℕ, 0 < rBase n := by
    intro n
    -- Proof comment: the baseline exponent is a fixed positive fraction of `β / α`.
    dsimp [rBase]
    have hα : 0 < αBase n := (hKolBase n).alpha_pos
    have hβ : 0 < βBase n := (hKolBase n).beta_pos
    positivity
  have hrBaseLt : ∀ n : ℕ, ((rBase n : ℝ≥0) : ℝ) < βBase n / αBase n := by
    intro n
    -- Proof comment: dividing by `2 * α` keeps the exponent strictly below the admissible
    -- threshold `β / α`.
    have hα : 0 < (αBase n : ℝ) := by
      exact_mod_cast (hKolBase n).alpha_pos
    have hβ : 0 < (βBase n : ℝ) := by
      exact_mod_cast (hKolBase n).beta_pos
    have htwoα : 0 < (((2 : ℝ≥0) * αBase n : ℝ)) := by
      positivity
    have hαlt : (αBase n : ℝ) < (((2 : ℝ≥0) * αBase n : ℝ)) := by
      calc
        (αBase n : ℝ) < (αBase n : ℝ) + (αBase n : ℝ) := by linarith
        _ = (((2 : ℝ≥0) * αBase n : ℝ)) := by
          norm_num [two_mul]
    change (βBase n : ℝ) / ((2 : ℝ≥0) * αBase n) < (βBase n : ℝ) / (αBase n : ℝ)
    exact (div_lt_div_iff_of_pos_left hβ htwoα hα).2 hαlt
  let YBase : ℕ → NNReal → Ω → ℝ := fun n ↦
    Classical.choose <|
      _root_.ProbabilityTheory.IsKolmogorovProcessOnIcc.exists_holderModification
        (μ := μ)
        (X := X)
        (T := n)
        (α := αBase n)
        (β := βBase n)
        (C := CBase n)
        (q := rBase n)
        (hKolBase n)
        (hrBasePos n)
        (hrBaseLt n)
  have hYBaseSpec :
      ∀ n : ℕ,
        (∀ t : NNReal, t ≤ n → X t =ᵐ[μ] YBase n t) ∧
          (∀ ω : Ω, ∃ K : ℝ≥0,
            HolderOnWith K (rBase n) (fun t : NNReal ↦ YBase n t ω) (Set.Icc (0 : NNReal) n)) := by
    intro n
    -- Proof comment: each baseline family member is exactly the finite-horizon version produced
    -- by the interval-local Kolmogorov--Chentsov theorem at the chosen baseline exponent.
    exact Classical.choose_spec <|
      _root_.ProbabilityTheory.IsKolmogorovProcessOnIcc.exists_holderModification
        (μ := μ)
        (X := X)
        (T := n)
        (α := αBase n)
        (β := βBase n)
        (C := CBase n)
        (q := rBase n)
        (hKolBase n)
        (hrBasePos n)
        (hrBaseLt n)
  let witnessAlpha : WitnessSlot (μ := μ) X → ℝ≥0 := fun w ↦ Classical.choose w.2
  let witnessBeta : WitnessSlot (μ := μ) X → ℝ≥0 := fun w ↦
    Classical.choose (Classical.choose_spec w.2)
  let witnessC : WitnessSlot (μ := μ) X → ℝ≥0 := fun w ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec w.2))
  have hWitnessData :
      ∀ w : WitnessSlot (μ := μ) X,
        IsKolmogorovProcessOnIcc μ X w.1.1 (witnessAlpha w) (witnessBeta w) (witnessC w) ∧
          ((positiveRatExponent w.1.2 : ℝ)) < witnessBeta w / witnessAlpha w := by
    intro w
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w.2))
  let YWitness : WitnessSlot (μ := μ) X → NNReal → Ω → ℝ := fun w ↦
    Classical.choose <|
      _root_.ProbabilityTheory.IsKolmogorovProcessOnIcc.exists_holderModification
        (μ := μ)
        (X := X)
        (T := w.1.1)
        (α := witnessAlpha w)
        (β := witnessBeta w)
        (C := witnessC w)
        (q := positiveRatExponent w.1.2)
        (hWitnessData w).1
        (positiveRatExponent_pos w.1.2)
        (hWitnessData w).2
  have hYWitnessSpec :
      ∀ w : WitnessSlot (μ := μ) X,
        (∀ t : NNReal, t ≤ w.1.1 → X t =ᵐ[μ] YWitness w t) ∧
          (∀ ω : Ω, ∃ K : ℝ≥0,
            HolderOnWith K (positiveRatExponent w.1.2)
              (fun t : NNReal ↦ YWitness w t ω) (Set.Icc (0 : NNReal) w.1.1)) := by
    intro w
    -- Proof comment: witness family members use the admissible positive rational exponents stored
    -- in `WitnessSlot`.
    exact Classical.choose_spec <|
      _root_.ProbabilityTheory.IsKolmogorovProcessOnIcc.exists_holderModification
        (μ := μ)
        (X := X)
        (T := w.1.1)
        (α := witnessAlpha w)
        (β := witnessBeta w)
        (C := witnessC w)
        (q := positiveRatExponent w.1.2)
        (hWitnessData w).1
        (positiveRatExponent_pos w.1.2)
        (hWitnessData w).2
  refine
    { rBase := rBase
      YBase := YBase
      YWitness := YWitness
      hrBasePos := hrBasePos
      hYBaseMod := fun n ↦ (hYBaseSpec n).1
      hYBaseHolder := fun n ↦ (hYBaseSpec n).2
      hYWitnessMod := fun w ↦ (hYWitnessSpec w).1
      hYWitnessHolder := fun w ↦ (hYWitnessSpec w).2 }

omit [IsProbabilityMeasure μ] in
/-- Any family member is a modification of the original process on its
own horizon. -/
private lemma familyVersion_modification
    {X : NNReal → Ω → ℝ}
    {YBase : ℕ → NNReal → Ω → ℝ}
    {YWitness : WitnessSlot (μ := μ) X → NNReal → Ω → ℝ}
    (hYBaseMod :
      ∀ n : ℕ, ∀ t : NNReal, t ≤ n → X t =ᵐ[μ] YBase n t)
    (hYWitnessMod :
      ∀ w : WitnessSlot (μ := μ) X, ∀ t : NNReal, t ≤ w.1.1 → X t =ᵐ[μ] YWitness w t)
    (i : FamilyIndex (μ := μ) X)
    (t : NNReal)
    (ht :
      t ≤ familyHorizon (μ := μ) (X := X) i) :
    X t =ᵐ[μ] familyVersion (μ := μ) (X := X) YBase YWitness i t := by
  -- Proof comment: split into the baseline and witness branches of the family index.
  cases i with
  | inl n =>
      simpa [familyHorizon, familyVersion] using hYBaseMod n t ht
  | inr w =>
      simpa [familyHorizon, familyVersion] using hYWitnessMod w t ht

/-- A countable family of finite-horizon Hölder versions patches into a
global modification outside one master null set. -/
private def PatchedProcessData.ofHolderFamilies
    {X : NNReal → Ω → ℝ}
    (data : HolderFamiliesData (μ := μ) X) :
    PatchedProcessData (μ := μ) X := by
  classical
  let Y := data.toIndexedVersions
  let r := familyExponent (μ := μ) (X := X) data.rBase
  have hmod :
      ∀ i : FamilyIndex (μ := μ) X,
        ∀ t : NNReal, t ≤ familyHorizon (μ := μ) (X := X) i → X t =ᵐ[μ] Y i t :=
    familyVersion_modification data.hYBaseMod data.hYWitnessMod
  have hr :
      ∀ i : FamilyIndex (μ := μ) X, 0 < r i := by
    intro i
    cases i with
    | inl n =>
        simpa [r, familyExponent] using data.hrBasePos n
    | inr w =>
        simpa [r, familyExponent] using positiveRatExponent_pos w.1.2
  have hY :
      ∀ i : FamilyIndex (μ := μ) X, ∀ ω : Ω, ∃ K : ℝ≥0,
        HolderOnWith K (r i) (fun t : NNReal ↦ Y i t ω)
          (Set.Icc (0 : NNReal) (familyHorizon (μ := μ) (X := X) i)) := by
    intro i ω
    cases i with
    | inl n =>
        simpa [Y, r, HolderFamiliesData.toIndexedVersions, familyVersion, familyExponent,
          familyHorizon] using data.hYBaseHolder n ω
    | inr w =>
        simpa [Y, r, HolderFamiliesData.toIndexedVersions, familyVersion, familyExponent,
          familyHorizon] using data.hYWitnessHolder w ω
  let patchWitness :=
    exists_nullSet_of_countable_holderVersions
      (μ := μ)
      (X := X)
      (T := familyHorizon (μ := μ) (X := X))
      (r := r)
      (Y := Y)
      hmod
      hr
      hY
  let N : Set Ω := Classical.choose patchWitness
  have hNZero : μ N = 0 := (Classical.choose_spec patchWitness).2.1
  have hPatch :
      ∀ ⦃ω : Ω⦄, ω ∉ N →
        ∀ i j : FamilyIndex (μ := μ) X, ∀ t : NNReal,
          t ≤ min (familyHorizon (μ := μ) (X := X) i) (familyHorizon (μ := μ) (X := X) j) →
            Y i t ω = Y j t ω :=
    (Classical.choose_spec patchWitness).2.2
  refine
    { rBase := data.rBase
      YBase := data.YBase
      YWitness := data.YWitness
      N := N
      hrBasePos := data.hrBasePos
      hYBaseMod := data.hYBaseMod
      hYBaseHolder := data.hYBaseHolder
      hYWitnessHolder := data.hYWitnessHolder
      hBaseIndexLe := ?_
      hNZero := hNZero
      hModXtilde := ?_
      hPatch := ?_ }
  · intro t
    -- Proof comment: `baseIndexOf t` uses the ceiling horizon, which always contains `t`.
    change t ≤ (Nat.ceil (t : ℝ) : NNReal)
    exact_mod_cast Nat.le_ceil (t : ℝ)
  · intro t
    -- Proof comment: off the master null set, the patched process equals the baseline family
    -- member at the ceiling horizon, and that family member is already a modification of `X`.
    have hNae : ∀ᵐ ω ∂μ, ω ∉ N := by
      rw [ae_iff]
      simpa using hNZero
    have hceil : t ≤ (Nat.ceil (t : ℝ) : NNReal) := by
      exact_mod_cast Nat.le_ceil (t : ℝ)
    filter_upwards [hNae, data.hYBaseMod (Nat.ceil (t : ℝ)) t hceil] with ω hω hXt
    have hpatched :
        patchedProcess (μ := μ) (X := X) data.YBase data.YWitness N t ω =
          data.YBase (Nat.ceil (t : ℝ)) t ω := by
      simp [patchedProcess, hω, familyVersion, baseIndexOf]
    exact hXt.trans hpatched.symm
  · intro ω hω i j t ht
    simpa only [Y, HolderFamiliesData.toIndexedVersions] using hPatch hω i j t ht

/-- Construct the countable patched modification together with the
baseline and witness families needed for the local Hölder and deterministic-event arguments. -/
private def PatchedProcessData.ofBounds
    {X : NNReal → Ω → ℝ}
    (hbound :
      ∀ T : NNReal,
        ∃ α β C : ℝ≥0, IsKolmogorovProcessOnIcc μ X T α β C) :
    PatchedProcessData (μ := μ) X := by
  -- Proof comment: first package the finite-horizon family, then apply the one-time master
  -- patching construction.
  exact
    PatchedProcessData.ofHolderFamilies
      (μ := μ)
      (X := X)
      (HolderFamiliesData.ofBounds (μ := μ) (X := X) hbound)


omit [IsProbabilityMeasure μ] in
/-- Outside the master null set, the patched process is already in the
baseline normal form indexed by `baseIndexOf t`. -/
private lemma patchedProcess_eq_familyVersion_baseIndex_offNull
    {X : NNReal → Ω → ℝ}
    {YBase : ℕ → NNReal → Ω → ℝ}
    {YWitness : WitnessSlot (μ := μ) X → NNReal → Ω → ℝ}
    {N : Set Ω} {ω : Ω}
    (hω : ω ∉ N)
    (t : NNReal) :
    patchedProcess (μ := μ) (X := X) YBase YWitness N t ω =
      familyVersion (μ := μ) (X := X) YBase YWitness
        (baseIndexOf (μ := μ) (X := X) t) t ω := by
  -- Proof comment: the patch definition only branches on membership in the master null set.
  simp [patchedProcess, hω]

omit [IsProbabilityMeasure μ] in
/-- Outside the master null set, the patched process agrees with any
family member on that member's time interval. -/
private lemma patchedProcess_eqOn_familyMember_offNull
    {X : NNReal → Ω → ℝ}
    {YBase : ℕ → NNReal → Ω → ℝ}
    {YWitness : WitnessSlot (μ := μ) X → NNReal → Ω → ℝ}
    {N : Set Ω}
    (hBaseIndexLe :
      ∀ t : NNReal,
        t ≤ familyHorizon (μ := μ) (X := X) (baseIndexOf (μ := μ) (X := X) t))
    (hPatch :
      ∀ ⦃ω : Ω⦄, ω ∉ N →
        ∀ i j : FamilyIndex (μ := μ) X, ∀ t : NNReal,
          t ≤ min (familyHorizon (μ := μ) (X := X) i) (familyHorizon (μ := μ) (X := X) j) →
            familyVersion (μ := μ) (X := X) YBase YWitness i t ω =
              familyVersion (μ := μ) (X := X) YBase YWitness j t ω)
    {ω : Ω}
    (hω : ω ∉ N)
    (i : FamilyIndex (μ := μ) X) :
    Set.EqOn
      (fun t : NNReal ↦ patchedProcess (μ := μ) (X := X) YBase YWitness N t ω)
      (fun t : NNReal ↦ familyVersion (μ := μ) (X := X) YBase YWitness i t ω)
      (Set.Icc (0 : NNReal) (familyHorizon (μ := μ) (X := X) i)) := by
  -- Proof comment: normalize the patched process to its base index and then use the overlap API
  -- at time `t`.
  intro t ht
  calc
    patchedProcess (μ := μ) (X := X) YBase YWitness N t ω
        = familyVersion (μ := μ) (X := X) YBase YWitness
            (baseIndexOf (μ := μ) (X := X) t) t ω :=
      patchedProcess_eq_familyVersion_baseIndex_offNull (μ := μ) (X := X) hω t
    _ = familyVersion (μ := μ) (X := X) YBase YWitness i t ω :=
      hPatch hω (baseIndexOf (μ := μ) (X := X) t) i t <|
        le_min (hBaseIndexLe t) ht.2

omit [IsProbabilityMeasure μ] in
/-- Outside the master null set, the patched process is locally
`γ`-Hölder at every time once an admissible finite-horizon witness exponent is chosen. -/
private lemma locallyHolderWith_patchedProcess
    {X : NNReal → Ω → ℝ}
    {YBase : ℕ → NNReal → Ω → ℝ}
    {YWitness : WitnessSlot (μ := μ) X → NNReal → Ω → ℝ}
    {N : Set Ω}
    (hBaseIndexLe :
      ∀ t : NNReal,
        t ≤ familyHorizon (μ := μ) (X := X) (baseIndexOf (μ := μ) (X := X) t))
    (hPatch :
      ∀ ⦃ω : Ω⦄, ω ∉ N →
        ∀ i j : FamilyIndex (μ := μ) X, ∀ t : NNReal,
          t ≤ min (familyHorizon (μ := μ) (X := X) i) (familyHorizon (μ := μ) (X := X) j) →
            familyVersion (μ := μ) (X := X) YBase YWitness i t ω =
              familyVersion (μ := μ) (X := X) YBase YWitness j t ω)
    (hYWitnessHolder :
      ∀ w : WitnessSlot (μ := μ) X, ∀ ω : Ω, ∃ K : ℝ≥0,
        HolderOnWith K (positiveRatExponent w.1.2)
          (fun t : NNReal ↦ YWitness w t ω) (Set.Icc (0 : NNReal) w.1.1))
    {γ : ℝ≥0}
    (hγ0 : 0 < γ)
    (hAdmissible :
      ∀ T : NNReal,
        ∃ α β C : ℝ≥0, IsKolmogorovProcessOnIcc μ X T α β C ∧ (γ : ℝ) < β / α)
    {ω : Ω}
    (hω : ω ∉ N)
    (t : NNReal) :
    LocallyHolderWith γ
      (fun s : NNReal ↦ patchedProcess (μ := μ) (X := X) YBase YWitness N s ω) := by
  let _ := t
  intro x
  let n : ℕ := Nat.ceil (x : ℝ) + 1
  have hxlt : x < (n : NNReal) := by
    -- Proof comment: the witness horizon is chosen strictly above the current time.
    have hxceil : x ≤ (Nat.ceil (x : ℝ) : NNReal) := by
      exact_mod_cast Nat.le_ceil (x : ℝ)
    have hceilSucc : (Nat.ceil (x : ℝ) : NNReal) < n := by
      exact_mod_cast Nat.lt_succ_self (Nat.ceil (x : ℝ))
    exact lt_of_le_of_lt hxceil hceilSucc
  rcases hAdmissible (n : NNReal) with ⟨α, β, C, hKol, hγlt⟩
  obtain ⟨q, hγq, hqβ⟩ := exists_rat_btwn hγlt
  have hγ0R : 0 < (γ : ℝ) := by
    exact_mod_cast hγ0
  have hq0R : 0 < (q : ℝ) := lt_trans hγ0R hγq
  have hq0 : 0 < q := by
    exact_mod_cast hq0R
  let qPos : PositiveRatExponent := ⟨q, by exact_mod_cast hq0⟩
  let w : WitnessSlot (μ := μ) X :=
    ⟨(n, qPos), ⟨α, β, C, hKol, by exact hqβ⟩⟩
  rcases hYWitnessHolder w ω with ⟨Kq, hKq⟩
  have hγleq : γ ≤ positiveRatExponent qPos := by
    exact_mod_cast le_of_lt hγq
  rcases
    HolderOnWith.exists_holderOnWith_of_le
      (f := fun s : NNReal ↦ YWitness w s ω)
      (r := positiveRatExponent w.1.2)
      (s := γ)
      (A := Set.Icc (0 : NNReal) w.1.1)
      ⟨Kq, hKq⟩
      hγleq
      (Metric.isBounded_Icc (0 : NNReal) w.1.1) with
    ⟨Kγ, hKγ⟩
  have hEqOn :=
    patchedProcess_eqOn_familyMember_offNull
      (μ := μ)
      (X := X)
      (YBase := YBase)
      (YWitness := YWitness)
      (N := N)
      hBaseIndexLe
      hPatch
      hω
      (Sum.inr w)
  refine ⟨Set.Iio (n : NNReal), Iio_mem_nhds hxlt, Kγ, ?_⟩
  intro s hs u hu
  -- Proof comment: on the neighborhood `Iio n`, the patched process agrees with the chosen
  -- witness path, so the interval Hölder estimate transfers verbatim.
  have hsIcc : s ∈ Set.Icc (0 : NNReal) w.1.1 := ⟨bot_le, hs.le⟩
  have huIcc : u ∈ Set.Icc (0 : NNReal) w.1.1 := ⟨bot_le, hu.le⟩
  have hsEq :
      patchedProcess (μ := μ) (X := X) YBase YWitness N s ω = YWitness w s ω := by
    simpa [familyVersion, familyHorizon] using hEqOn hsIcc
  have huEq :
      patchedProcess (μ := μ) (X := X) YBase YWitness N u ω = YWitness w u ω := by
    simpa [familyVersion, familyHorizon] using hEqOn huIcc
  simpa [hsEq, huEq] using hKγ s hsIcc u huIcc

/-- The deterministic Hölder event for a finite-horizon witness can be
transferred to the patched global process outside the master overlap null set. -/
private lemma exists_deterministicHolderConstant_of_patchedProcess
    {X : NNReal → Ω → ℝ}
    {YBase : ℕ → NNReal → Ω → ℝ}
    {YWitness : WitnessSlot (μ := μ) X → NNReal → Ω → ℝ}
    {N : Set Ω}
    {rBase : ℕ → ℝ≥0}
    (hNZero : μ N = 0)
    (hBaseIndexLe :
      ∀ t : NNReal,
        t ≤ familyHorizon (μ := μ) (X := X) (baseIndexOf (μ := μ) (X := X) t))
    (hrBasePos : ∀ n : ℕ, 0 < rBase n)
    (hYBaseMod :
      ∀ n : ℕ, ∀ t : NNReal, t ≤ n → X t =ᵐ[μ] YBase n t)
    (hYBaseHolder :
      ∀ n : ℕ, ∀ ω : Ω, ∃ K : ℝ≥0,
        HolderOnWith K (rBase n) (fun t : NNReal ↦ YBase n t ω) (Set.Icc (0 : NNReal) n))
    (hPatch :
      ∀ ⦃ω : Ω⦄, ω ∉ N →
        ∀ i j : FamilyIndex (μ := μ) X, ∀ t : NNReal,
          t ≤ min (familyHorizon (μ := μ) (X := X) i) (familyHorizon (μ := μ) (X := X) j) →
            familyVersion (μ := μ) (X := X) YBase YWitness i t ω =
              familyVersion (μ := μ) (X := X) YBase YWitness j t ω)
    {T α β C γ : ℝ≥0}
    (hKol : IsKolmogorovProcessOnIcc μ X T α β C)
    (hγ0 : 0 < γ)
    (hγlt : (γ : ℝ) < β / α)
    (ε : ℝ)
    (hε : 0 < ε) :
    ∃ K : ℝ≥0,
      ENNReal.ofReal (1 - ε) ≤
        μ {
          ω |
            HolderOnWith K γ
              (fun t : NNReal ↦ patchedProcess (μ := μ) (X := X) YBase YWitness N t ω)
              (Set.Icc (0 : NNReal) T)
        } := by
  let n : ℕ := Nat.ceil (T : ℝ)
  have hTceil : T ≤ (n : NNReal) := by
    exact_mod_cast Nat.le_ceil (T : ℝ)
  rcases
    _root_.ProbabilityTheory.IsKolmogorovProcessOnIcc.exists_holderModification
      (μ := μ)
      (X := X)
      (T := T)
      (α := α)
      (β := β)
      (C := C)
      (q := γ)
      hKol
      hγ0
      hγlt with
    ⟨YT, hYTMod, hYTHolder⟩
  rcases
    exists_holderConstant_of_pathwise_holderOnWith
      (μ := μ)
      (Y := YT)
      (q := γ)
      (γ := γ)
      (Metric.isBounded_Icc (0 : NNReal) T)
      le_rfl
      hYTHolder
      ε
      hε with
    ⟨K, hK⟩
  have hmin : min (n : NNReal) T = T := min_eq_right hTceil
  rcases
    indistinguishable_on_overlap_of_holderVersions
      (μ := μ)
      (X := X)
      (Y := YBase n)
      (Z := YT)
      (S := n)
      (T := T)
      (rY := rBase n)
      (rZ := γ)
      (hXY := hYBaseMod n)
      (hXZ := hYTMod)
      (hrY := hrBasePos n)
      (hrZ := hγ0)
      (hY := hYBaseHolder n)
      (hZ := hYTHolder) with
    ⟨Noverlap, _, hNoverlapZero, hNoverlapSub⟩
  have hBaseFreshEq :
      ∀ ⦃ω : Ω⦄, ω ∉ Noverlap →
        Set.EqOn (fun t : NNReal ↦ YBase n t ω) (fun t : NNReal ↦ YT t ω)
          (Set.Icc (0 : NNReal) T) := by
    intro ω hω t ht
    by_contra hneq
    exact hω <| hNoverlapSub ⟨t, by simpa [hmin] using ht⟩ hneq
  have hUnionZero : μ (N ∪ Noverlap) = 0 := measure_union_null hNZero hNoverlapZero
  have hEq :
      ∀ ⦃ω : Ω⦄, ω ∉ N ∪ Noverlap →
        Set.EqOn
          (fun t : NNReal ↦ YT t ω)
          (fun t : NNReal ↦ patchedProcess (μ := μ) (X := X) YBase YWitness N t ω)
          (Set.Icc (0 : NNReal) T) := by
    intro ω hω t ht
    have hωN : ω ∉ N := fun hNmem ↦ hω (Or.inl hNmem)
    have hωOverlap : ω ∉ Noverlap := fun hNmem ↦ hω (Or.inr hNmem)
    have hPatchBase :=
      patchedProcess_eqOn_familyMember_offNull
        (μ := μ)
        (X := X)
        (YBase := YBase)
        (YWitness := YWitness)
        (N := N)
        hBaseIndexLe
        hPatch
        hωN
        (Sum.inl n)
    have hPatchBaseAt :
        patchedProcess (μ := μ) (X := X) YBase YWitness N t ω = YBase n t ω := by
      simpa [familyVersion, familyHorizon] using hPatchBase ⟨ht.1, ht.2.trans hTceil⟩
    have hBaseFreshAt : YBase n t ω = YT t ω := hBaseFreshEq hωOverlap ht
    exact hBaseFreshAt.symm.trans hPatchBaseAt.symm
  have hEventEq :=
    holderEvent_aeEq_of_eqOn_offNull
      (μ := μ)
      (Y := YT)
      (Z := fun t : NNReal ↦ patchedProcess (μ := μ) (X := X) YBase YWitness N t)
      (s := Set.Icc (0 : NNReal) T)
      (K := K)
      (γ := γ)
      (N := N ∪ Noverlap)
      hUnionZero
      hEq
  refine ⟨K, ?_⟩
  calc
    ENNReal.ofReal (1 - ε) ≤
        μ {ω | HolderOnWith K γ (fun t : NNReal ↦ YT t ω) (Set.Icc (0 : NNReal) T)} := hK
    _ =
        μ {
          ω |
            HolderOnWith K γ
              (fun t : NNReal ↦ patchedProcess (μ := μ) (X := X) YBase YWitness N t ω)
              (Set.Icc (0 : NNReal) T)
        } := by
          simpa using measure_congr hEventEq


end ProbabilityTheory

/-- Suppose a real-valued process on `ℝ≥0` satisfies a Kolmogorov–Chentsov moment
bound on each finite interval `[0,T]`, with parameters allowed to depend on `T`.
There is one modification whose every path is locally `γ`-Hölder for each `γ > 0`
such that each horizon admits a bound with `γ < β / α`. For each fixed horizon
with a bound satisfying `0 < γ < β / α` and each `ε > 0`, the same modification
has a deterministic Hölder constant on that interval with probability at least `1 - ε`. -/
public theorem exists_modification_with_locally_holder_paths
    {X : NNReal → Ω → ℝ}
    (hbound :
      ∀ T : NNReal,
        ∃ α β C : ℝ≥0, IsKolmogorovProcessOnIcc μ X T α β C) :
    ∃ Xtilde : NNReal → Ω → ℝ,
      AreModifications μ X Xtilde ∧
        (∀ γ : ℝ≥0, 0 < γ →
          (∀ T : NNReal,
            ∃ α β C : ℝ≥0, IsKolmogorovProcessOnIcc μ X T α β C ∧ (γ : ℝ) < β / α) →
              ∀ ω : Ω, LocallyHolderWith γ (fun t : NNReal ↦ Xtilde t ω)) ∧
        ∀ (T α β C γ : ℝ≥0),
          IsKolmogorovProcessOnIcc μ X T α β C →
          0 < γ →
            (γ : ℝ) < β / α →
              ∀ ε : ℝ, 0 < ε → ∃ K : ℝ≥0,
                ENNReal.ofReal (1 - ε) ≤
                  μ {
                    ω | HolderOnWith K γ (fun t : NNReal ↦ Xtilde t ω) (Set.Icc (0 : NNReal) T)
                  } := by
  let data := PatchedProcessData.ofBounds (μ := μ) (X := X) hbound
  refine
    ⟨data.toProcess,
      data.hModXtilde,
      ?_,
      ?_⟩
  · intro γ hγ0 hAdmissible ω
    by_cases hω : ω ∈ data.N
    · -- Proof comment: on the exceptional null set, the patched path is identically zero.
      intro x
      refine ⟨Set.univ, Filter.univ_mem, 0, ?_⟩
      intro s _ t _
      simp [PatchedProcessData.toProcess, patchedProcess, hω]
    · -- Proof comment: off the master null set, use the witness-family transfer lemma.
      simpa [PatchedProcessData.toProcess] using
        locallyHolderWith_patchedProcess
          (μ := μ)
          (X := X)
          (YBase := data.YBase)
          (YWitness := data.YWitness)
          (N := data.N)
          data.hBaseIndexLe
          data.hPatch
          data.hYWitnessHolder
          hγ0
          hAdmissible
          hω
          0
  · intro T α β C γ hKol hγ0 hγlt ε hε
    -- Proof comment: the deterministic event estimate is the finite-horizon transfer lemma applied
    -- to the packaged patched process.
    simpa [PatchedProcessData.toProcess] using
      exists_deterministicHolderConstant_of_patchedProcess
        (μ := μ)
        (X := X)
        (YBase := data.YBase)
        (YWitness := data.YWitness)
        (N := data.N)
        (rBase := data.rBase)
        data.hNZero
        data.hBaseIndexLe
        data.hrBasePos
        data.hYBaseMod
        data.hYBaseHolder
        data.hPatch
        hKol
        hγ0
        hγlt
        ε
        hε
