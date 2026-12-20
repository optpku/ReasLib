/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Entropy.CircleRotation
public import ReasLib.Probability.Distributions.BinaryExpansion
import ReasLib.Probability.Entropy.Finite
import Mathlib.Analysis.Real.OfDigits
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import ReasLib.MeasureTheory.Measure.Measurability
public import ReasLib.Probability.PMF.Uniform

/-!
# Entropy of circle doubling

Doubling modulo one preserves Haar measure on the unit additive circle.
The itinerary of a point through the two half circles gives its binary
code and has the law of independent fair bits. The half-circle partition
generates the measurable dynamics, and each block of length `n` has
entropy per step `log 2`. The Kolmogorov–Sinai entropy is therefore
`log 2`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

open MeasureTheory ProbabilityTheory MeasurableFinpartition
open scoped ProbabilityTheory BigOperators

noncomputable section

namespace UnitAddCircle

/-- The mod-one doubling map on the additive-circle model of `[0,1)`. -/
def doubling : UnitAddCircle → UnitAddCircle :=
  fun x ↦ (2 : ℤ) • x

-- Proof sketch: multiplication by `2` on `AddCircle 1` is a continuous surjective group
-- endomorphism preserving Haar measure; identify Haar measure on `AddCircle 1` with Lebesgue
-- measure on `[0,1)`.
/-- The mod-one doubling map preserves Lebesgue/Haar measure on the circle. -/
theorem measurePreserving_doubling :
    MeasurePreserving doubling volume volume := by
  exact Measure.measurePreserving_zsmul volume (by norm_num : (2 : ℤ) ≠ 0)

/-- The `n`th iterate of `doubling` is multiplication by
`2 ^ n` on `UnitAddCircle`. -/
theorem iterate_doubling (n : ℕ) :
    doubling^[n] = fun x : UnitAddCircle ↦ ((2 : ℤ) ^ n) • x := by
  -- Proof comment: iterate the fixed doubling endomorphism and collect the repeated `zsmul`
  -- factors into the integer power `2 ^ n`.
  induction n with
  | zero =>
      funext x
      simp
  | succ n ih =>
      funext x
      simp [Function.iterate_succ_apply', doubling, ih, pow_succ, smul_smul, mul_comm]

/-- On a chart point `x ∈ [0,1)`, the `[0,1)` coordinate of the
`n`th doubling iterate is the fractional part of `2 ^ n * x`. -/
private theorem equivIco_modOneDoubling_iterate_eq_fract_pow_mul
    (n : ℕ) (x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) :
    (AddCircle.equivIco (1 : ℝ) 0 ((doubling^[n]) ((x : ℝ) : UnitAddCircle)) : ℝ) =
      Int.fract ((((2 : ℤ) ^ n : ℤ) : ℝ) * (x : ℝ)) := by
  -- Proof comment: rewrite the iterate as integer multiplication on the circle, then evaluate the
  -- canonical `[0,1)` chart of the resulting quotient class by the standard `Int.fract` formula.
  rw [iterate_doubling]
  dsimp only
  rw [← AddCircle.coe_zsmul]
  simpa [zsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
    (AddCircle.coe_equivIco_mk_apply
      (p := (1 : ℝ)) (x := (((2 : ℤ) ^ n) • (x : ℝ))))

/-- The parity of `⌊2 y⌋` records whether the fractional part of `y`
lies in the right half of `[0,1)`. -/
private theorem finTwoEquiv_floorTwoMul_eq_true_iff_fract_mem_rightHalf {y : ℝ} (hy : 0 ≤ y) :
    finTwoEquiv (Fin.ofNat 2 ⌊2 * y⌋₊) = true ↔ Int.fract y ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  have hfin_mod (n : ℕ) : finTwoEquiv (Fin.ofNat 2 n) = true ↔ n % 2 = 1 := by
    have htrue : finTwoEquiv (1 : Fin 2) = true := by
      decide
    have hcast_iff : Fin.ofNat 2 n = (1 : Fin 2) ↔ n % 2 = 1 := by
      rw [Fin.ext_iff]
      simp [Fin.val_natCast]
    constructor
    · intro h
      have hcast : Fin.ofNat 2 n = (1 : Fin 2) := by
        apply finTwoEquiv.injective
        simpa [htrue] using h
      exact hcast_iff.mp hcast
    · intro h
      have hcast : Fin.ofNat 2 n = (1 : Fin 2) := hcast_iff.mpr h
      simpa [htrue] using congrArg finTwoEquiv hcast
  have hy_decomp : y = Int.fract y + (⌊y⌋₊ : ℝ) := by
    -- Proof comment: replace the integer floor term in `fract_add_floor` by the nonnegative
    -- natural floor, since `hy` keeps the floor of `y` nonnegative.
    calc
      y = Int.fract y + (⌊y⌋ : ℤ) := by
        simpa [add_comm] using (Int.fract_add_floor y).symm
      _ = Int.fract y + (⌊y⌋₊ : ℝ) := by
        congr 1
        exact_mod_cast (Int.natCast_floor_eq_floor hy).symm
  have hmul :
      2 * (Int.fract y + (⌊y⌋₊ : ℝ)) = 2 * Int.fract y + (2 * ⌊y⌋₊ : ℝ) := by
    ring
  have hfract_nonneg : 0 ≤ 2 * Int.fract y :=
    mul_nonneg (by norm_num) (Int.fract_nonneg y)
  have hfloor_split : ⌊2 * y⌋₊ = ⌊2 * Int.fract y⌋₊ + 2 * ⌊y⌋₊ := by
    -- Proof comment: after splitting `y` into fractional and integral parts, the natural floor
    -- only sees the fractional contribution plus an even natural offset.
    have hy_two :
        2 * y = 2 * Int.fract y + (2 * ⌊y⌋₊ : ℝ) := by
      calc
        2 * y = 2 * (Int.fract y + (⌊y⌋₊ : ℝ)) := by
          simpa using congrArg (fun t : ℝ ↦ 2 * t) hy_decomp
        _ = 2 * Int.fract y + (2 * ⌊y⌋₊ : ℝ) := hmul
    calc
      ⌊2 * y⌋₊ = ⌊2 * Int.fract y + (2 * ⌊y⌋₊ : ℝ)⌋₊ := by
        rw [hy_two]
      _ = ⌊2 * Int.fract y⌋₊ + 2 * ⌊y⌋₊ := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using
          Nat.floor_add_natCast hfract_nonneg (2 * ⌊y⌋₊)
  have hfloor_fract_lt_two : ⌊2 * Int.fract y⌋₊ < 2 := by
    -- Proof comment: because `fract y < 1`, doubling it stays below `2`, so its natural floor is
    -- either `0` or `1`.
    rw [Nat.floor_lt hfract_nonneg]
    have htwo : 2 * Int.fract y < (2 : ℝ) := by
      nlinarith [Int.fract_lt_one y]
    simpa using htwo
  have hmod :
      ⌊2 * y⌋₊ % 2 = ⌊2 * Int.fract y⌋₊ := by
    -- Proof comment: the extra term `2 * ⌊y⌋₊` is even, so it disappears modulo `2`.
    rw [hfloor_split]
    omega
  have hfloor_fract :
      ⌊2 * Int.fract y⌋₊ = 1 ↔ Int.fract y ∈ Set.Ico (1 / 2 : ℝ) 1 := by
    -- Proof comment: on the unit interval, doubling lands in `[1,2)` exactly on the right half
    -- `[1/2, 1)`.
    rw [Nat.floor_eq_iff hfract_nonneg]
    constructor
    · intro h
      norm_num at h
      constructor
      · have hhalf : (1 : ℝ) ≤ 2 * Int.fract y := by exact_mod_cast h.1
        nlinarith
      · nlinarith [h.2]
    · intro h
      constructor
      · have hhalf : (1 / 2 : ℝ) ≤ Int.fract y := h.1
        have hone : (1 : ℝ) ≤ 2 * Int.fract y := by
          nlinarith
        simpa using hone
      · have hlt : Int.fract y < (1 : ℝ) := h.2
        have hadd_lt : Int.fract y + Int.fract y < (1 : ℝ) + 1 := add_lt_add hlt hlt
        simpa [two_mul] using hadd_lt
  calc
    finTwoEquiv (Fin.ofNat 2 ⌊2 * y⌋₊) = true ↔ ⌊2 * y⌋₊ % 2 = 1 := hfin_mod _
    _ ↔ ⌊2 * Int.fract y⌋₊ = 1 := by rw [hmod]
    _ ↔ Int.fract y ∈ Set.Ico (1 / 2 : ℝ) 1 := hfloor_fract

/-- The `m`th binary digit of a chart point records whether the
`m`th doubling iterate falls into the right-half atom. -/
private theorem modOneDoublingDigit_eq_rightHalf_iff
    (x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) (m : ℕ) :
    finTwoEquiv (Real.digits (x : ℝ) 2 m) = true ↔
      ((doubling^[m]) ((x : ℝ) : UnitAddCircle)) ∈ rightHalf := by
  let y : ℝ := ((((2 : ℤ) ^ m : ℤ) : ℝ) * (x : ℝ))
  have hy : 0 ≤ y := by
    dsimp [y]
    have hpow : (0 : ℝ) ≤ ((((2 : ℤ) ^ m : ℤ) : ℝ)) := by
      norm_num
    exact mul_nonneg hpow x.2.1
  -- Proof comment: rewrite the right-half membership through the chart formula for doubling
  -- iterates, then normalize the binary digit to the parity test from the previous lemma.
  let z := (doubling^[m]) ((x : ℝ) : UnitAddCircle)
  let t := AddCircle.equivIco (1 : ℝ) 0 z
  have hz : ((t : ℝ) : UnitAddCircle) = z :=
    (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply z
  have ht : (t : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by simpa using t.2
  have hchart : (t : ℝ) = Int.fract y :=
    equivIco_modOneDoubling_iterate_eq_fract_pow_mul m x
  have hright : z ∈ rightHalf ↔ Int.fract y ∈ Set.Ico (1 / 2 : ℝ) 1 :=
    calc
      z ∈ rightHalf ↔ (t : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 := hz ▸ coe_mem_rightHalf_iff ht
      _ ↔ Int.fract y ∈ Set.Ico (1 / 2 : ℝ) 1 := by rw [hchart]
  have hdigit :
      Real.digits (x : ℝ) 2 m = Fin.ofNat 2 ⌊2 * y⌋₊ := by
    change Fin.ofNat 2 ⌊(x : ℝ) * 2 ^ (m + 1)⌋₊ = Fin.ofNat 2 ⌊2 * y⌋₊
    congr 1
    dsimp [y]
    norm_num [pow_succ, mul_assoc, mul_left_comm, mul_comm]
  rw [hdigit]
  exact (finTwoEquiv_floorTwoMul_eq_true_iff_fract_mem_rightHalf hy).trans hright.symm

/-- The right-half itinerary of a circle point is encoded as a binary
sequence. -/
noncomputable def doublingBinaryCode (z : UnitAddCircle) : ℕ → Bool := by
  classical
  exact fun n ↦ if ((doubling^[n]) z) ∈ rightHalf then true else false

/-- In the `[0,1)` chart, the binary code of the orbit agrees with the
ordinary binary digits of the chart coordinate. -/
private theorem modOneDoublingBinaryCode_eq_chartDigits (z : UnitAddCircle) :
    doublingBinaryCode z =
      fun n ↦ finTwoEquiv (Real.digits ((AddCircle.equivIco (1 : ℝ) 0 z :
        Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ)
        2 n) := by
  let x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1) := AddCircle.equivIco (1 : ℝ) 0 z
  have hx :
      (((x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ) : UnitAddCircle) = z := by
    -- Proof comment: `equivIco` followed by the quotient map is the identity on the circle.
    exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply z
  funext n
  by_cases hmem : ((doubling^[n]) z) ∈ rightHalf
  · have hdigit : finTwoEquiv (Real.digits (x : ℝ) 2 n) = true := by
      -- Proof comment: the digit/right-half characterization applies to the chart representative
      -- of `z`, and `hx` identifies that representative with `z` in the circle.
      exact (modOneDoublingDigit_eq_rightHalf_iff x n).2 (by simpa [hx] using hmem)
    simp [doublingBinaryCode, x, hmem, hdigit]
  · have hdigit : finTwoEquiv (Real.digits (x : ℝ) 2 n) = false := by
      -- Proof comment: if the digit were `true`, the right-half characterization would contradict
      -- the current branch assumption.
      cases hbool : finTwoEquiv (Real.digits (x : ℝ) 2 n) with
      | false =>
          simpa using hbool
      | true =>
          exfalso
          exact hmem (by
            simpa [hx] using
              (modOneDoublingDigit_eq_rightHalf_iff x n).1 (by simpa using hbool))
    simp [doublingBinaryCode, x, hmem, hdigit]

/-- Reinterpret the `[0,1)` chart as a point of the closed unit
interval. -/
private noncomputable def modOneDoublingChartToUnitInterval (z : UnitAddCircle) : unitInterval :=
  ⟨(AddCircle.equivIco (1 : ℝ) 0 z : ℝ),
    ⟨(AddCircle.equivIco (1 : ℝ) 0 z).2.1,
      le_of_lt (by simpa using (AddCircle.equivIco (1 : ℝ) 0 z).2.2)⟩⟩

/-- The Haar/Lebesgue measure on `UnitAddCircle` has no atom at `0`.
-/
private theorem volume_singleton_zero_unitAddCircle :
    (volume : Measure UnitAddCircle) ({(0 : UnitAddCircle)} : Set UnitAddCircle) = 0 := by
  let y : Set.Ioc (0 : ℝ) ((0 : ℝ) + 1) := AddCircle.equivIoc (1 : ℝ) 0 (0 : UnitAddCircle)
  have hpre :
      (AddCircle.equivIoc (1 : ℝ) 0) ⁻¹' ({y} : Set (Set.Ioc (0 : ℝ) ((0 : ℝ) + 1))) =
        ({(0 : UnitAddCircle)} : Set UnitAddCircle) := by
    ext z
    simp [y]
  calc
    (volume : Measure UnitAddCircle) ({(0 : UnitAddCircle)} : Set UnitAddCircle) =
        (volume : Measure UnitAddCircle)
          ((AddCircle.equivIoc (1 : ℝ) 0) ⁻¹' ({y} : Set (Set.Ioc (0 : ℝ) ((0 : ℝ) + 1)))) := by
      simpa [hpre]
    _ = (Measure.map (AddCircle.equivIoc (1 : ℝ) 0) (volume : Measure UnitAddCircle))
          ({y} : Set (Set.Ioc (0 : ℝ) ((0 : ℝ) + 1))) := by
      symm
      exact Measure.map_apply (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable
        (measurableSet_singleton y)
    _ = (Measure.comap Subtype.val (volume : Measure ℝ))
          ({y} : Set (Set.Ioc (0 : ℝ) ((0 : ℝ) + 1))) := by
      rw [(AddCircle.measurePreserving_equivIoc (T := (1 : ℝ)) (a := (0 : ℝ))).map_eq]
    _ = (volume : Measure ℝ) (Subtype.val '' ({y} : Set (Set.Ioc (0 : ℝ) ((0 : ℝ) + 1)))) := by
      rw [Measure.comap_apply _ Subtype.val_injective (fun _ ↦ measurableSet_Ioc.subtype_image) _
        (measurableSet_singleton y)]
    _ = (volume : Measure ℝ) ({(y : ℝ)} : Set ℝ) := by
      simp [y]
    _ = 0 := measure_singleton (y : ℝ)

/-- The `unitInterval`-valued chart is measurable. -/
private theorem measurable_modOneDoublingChartToUnitInterval :
    Measurable modOneDoublingChartToUnitInterval := by
  let g : UnitAddCircle → unitInterval := fun z ↦
    ⟨(AddCircle.equivIco (1 : ℝ) 0 z : ℝ),
      ⟨(AddCircle.equivIco (1 : ℝ) 0 z).2.1,
        le_of_lt (by simpa using (AddCircle.equivIco (1 : ℝ) 0 z).2.2)⟩⟩
  change Measurable g
  have hbase : Measurable fun z : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) := by
    exact measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  -- Proof comment: package the measurable real-valued chart into `unitInterval` using the
  -- defining bounds of `equivIco`.
  exact hbase.subtype_mk

/-- The circle chart to `unitInterval` preserves volume. -/
private theorem measurePreserving_modOneDoublingChartToUnitInterval :
    MeasurePreserving modOneDoublingChartToUnitInterval volume volume := by
  refine ⟨measurable_modOneDoublingChartToUnitInterval, ?_⟩
  have hchart_eq :
      (fun z : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)) =ᵐ[volume]
        fun z : UnitAddCircle ↦ (AddCircle.equivIoc (1 : ℝ) 0 z : ℝ) := by
    have hne_zero : ∀ᵐ z ∂(volume : Measure UnitAddCircle), z ≠ (0 : UnitAddCircle) := by
      rw [ae_iff]
      simpa using volume_singleton_zero_unitAddCircle
    filter_upwards [hne_zero] with z hz
    let x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1) := AddCircle.equivIco (1 : ℝ) 0 z
    have hx_ne : (x : ℝ) ≠ 0 := by
      intro hx_zero
      apply hz
      have hx_cast : ((x : ℝ) : UnitAddCircle) = z := by
        exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply z
      simpa [x, hx_zero] using hx_cast.symm
    have hx_ioc : (x : ℝ) ∈ Set.Ioc (0 : ℝ) ((0 : ℝ) + 1) := by
      constructor
      · exact lt_of_le_of_ne x.2.1 (Ne.symm hx_ne)
      · exact le_of_lt (by simpa [zero_add] using x.2.2)
    have hioc :
        (AddCircle.equivIoc (1 : ℝ) 0 z : ℝ) = (x : ℝ) := by
      have hz_eq : z = ((x : ℝ) : UnitAddCircle) := by
        exact ((AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply z).symm
      rw [hz_eq]
      simpa [x] using congrArg Subtype.val
        (AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) hx_ioc)
    simpa [x] using hioc.symm
  -- Proof comment: compare both `unitInterval` measures after pushing them to `ℝ` along the
  -- measurable embedding `Subtype.val`; on `ℝ` this becomes the standard `Ico` chart together with
  -- the null-singleton identification `Ico (0,1) =ᵐ Icc (0,1)`.
  apply (MeasurableEmbedding.map_injective unitInterval.measurableEmbedding_coe)
  calc
    Measure.map ((↑) : unitInterval → ℝ) (Measure.map modOneDoublingChartToUnitInterval volume) =
        Measure.map (fun z : UnitAddCircle ↦
          ((modOneDoublingChartToUnitInterval z : unitInterval) : ℝ)) volume := by
            exact Measure.map_map measurable_subtype_coe
              measurable_modOneDoublingChartToUnitInterval (μ := volume)
    _ = Measure.map (fun z : UnitAddCircle ↦
          (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)) volume := by
            rfl
    _ = Measure.map (fun z : UnitAddCircle ↦
          (AddCircle.equivIoc (1 : ℝ) 0 z : ℝ)) volume := by
            exact Measure.map_congr hchart_eq
    _ = Measure.map ((↑) : Set.Ioc (0 : ℝ) ((0 : ℝ) + 1) → ℝ)
          (Measure.map (AddCircle.equivIoc (1 : ℝ) 0) volume) := by
            symm
            exact Measure.map_map measurable_subtype_coe
              (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable (μ := volume)
    _ = Measure.map ((↑) : Set.Ioc (0 : ℝ) ((0 : ℝ) + 1) → ℝ)
          (Measure.comap Subtype.val volume) := by
            rw [(AddCircle.measurePreserving_equivIoc (T := (1 : ℝ)) (a := (0 : ℝ))).map_eq]
    _ = (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) := by
            rw [map_comap_subtype_coe measurableSet_Ioc]
            simpa [zero_add] using
              (Measure.restrict_congr_set
                (μ := (volume : Measure ℝ))
                (Ico_ae_eq_Ioc.symm : Set.Ioc (0 : ℝ) 1 =ᵐ[(volume : Measure ℝ)] Set.Ico (0 : ℝ) 1))
    _ = (volume : Measure ℝ).restrict unitInterval := by
            simpa [unitInterval] using
              (Measure.restrict_congr_set
                (μ := (volume : Measure ℝ))
                (Ico_ae_eq_Icc : Set.Ico (0 : ℝ) 1 =ᵐ[(volume : Measure ℝ)] Set.Icc (0 : ℝ) 1))
    _ = Measure.map ((↑) : unitInterval → ℝ) (volume : Measure unitInterval) := by
            symm
            exact unitInterval.measurePreserving_coe.map_eq

/-- The orbit code is measurable as a Bernoulli-sequence-valued map. -/
theorem measurable_doublingBinaryCode :
    Measurable doublingBinaryCode := by
  classical
  refine Measurable.of_eval ?_
  intro n
  let s : Set UnitAddCircle := (doubling^[n]) ⁻¹' rightHalf
  have hs : MeasurableSet s := by
    exact measurableSet_rightHalf.preimage
      (Measurable.iterate measurePreserving_doubling.measurable n)
  -- Proof comment: the `n`th digit is the indicator of the `n`th right-half iterate event.
  convert (measurable_const.piecewise hs measurable_const :
    Measurable (s.piecewise (fun _ : UnitAddCircle ↦ true) fun _ ↦ false)) using 1
  funext z
  simp [doublingBinaryCode, s, Set.piecewise]

/-- Because the `[0,1)` chart never hits the endpoint `1`, the orbit
code agrees with the canonical binary digits of the chart point in `unitInterval`. -/
private theorem modOneDoublingBinaryCode_eq_canonicalBinaryDigits_chart
    (z : UnitAddCircle) :
    doublingBinaryCode z =
      Real.binaryDigits (modOneDoublingChartToUnitInterval z) := by
  -- Proof comment: the chart value lies in `[0,1)`, so the canonical digit map uses the ordinary
  -- `Real.digits` branch rather than the exceptional endpoint branch at `1`.
  rw [modOneDoublingBinaryCode_eq_chartDigits]
  have hne :
      ((AddCircle.equivIco (1 : ℝ) 0 z : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ) ≠ 1 := by
    exact ne_of_lt (by simpa using (AddCircle.equivIco (1 : ℝ) 0 z).2.2)
  funext n
  simpa [Real.binaryDigits, modOneDoublingChartToUnitInterval, hne]

/-- Decoding the binary orbit code and taking its class modulo one recovers the original
circle point. -/
theorem doublingBinaryCode_decode (z : UnitAddCircle) :
    (((Real.fromBinary (doublingBinaryCode z) : unitInterval) : ℝ) : UnitAddCircle) = z := by
  rw [modOneDoublingBinaryCode_eq_canonicalBinaryDigits_chart, Real.fromBinary_binaryDigits]
  exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply z

/-- The binary itinerary pushes standard circle volume to the canonical binary digit measure,
which is the fair Bernoulli product measure. -/
theorem map_doublingBinaryCode_eq_binaryDigitMeasure :
    Measure.map doublingBinaryCode volume = ProbabilityTheory.binaryDigitMeasure := by
  -- Proof comment: rewrite the orbit code as the canonical binary digits of the measurable chart
  -- point, then push the ambient measure through the chart-to-`unitInterval` transport.
  calc
    Measure.map doublingBinaryCode volume =
        Measure.map (fun z : UnitAddCircle ↦
          Real.binaryDigits (modOneDoublingChartToUnitInterval z)) volume := by
            refine Measure.map_congr <| Filter.Eventually.of_forall ?_
            intro z
            exact modOneDoublingBinaryCode_eq_canonicalBinaryDigits_chart z
    _ = Measure.map Real.binaryDigits
          (Measure.map modOneDoublingChartToUnitInterval volume) := by
            symm
            exact Measure.map_map Real.measurable_binaryDigits
              measurable_modOneDoublingChartToUnitInterval (μ := volume)
    _ = Measure.map Real.binaryDigits (volume : Measure unitInterval) := by
            rw [measurePreserving_modOneDoublingChartToUnitInterval.map_eq]
    _ = ProbabilityTheory.binaryDigitMeasure := by
            rfl

/-- Truncating a Bernoulli sequence to its first `n` coordinates is a
measurable finite-valued map. -/
private theorem measurable_bernoulliPrefixProjection (n : ℕ+) :
    Measurable (fun ω : ℕ → Bool ↦ fun i : Fin n ↦ ω i) := by
  -- Proof comment: the finite restriction map is measurable coordinatewise.
  refine Measurable.of_eval fun i ↦ ?_
  simpa using (measurable_pi_apply (i : ℕ) :
    Measurable (fun ω : ℕ → Bool ↦ ω (i : ℕ)))

/-- The first `n` digits of the orbit code, viewed as a finite binary
word. -/
private noncomputable abbrev modOneDoublingPrefixCode (n : ℕ+) (z : UnitAddCircle) : Fin n → Bool :=
  fun i ↦ doublingBinaryCode z i

/-- Taking the first `n` digits of the doubling itinerary is measurable. -/
private theorem measurable_modOneDoublingPrefixCode (n : ℕ+) :
    Measurable (modOneDoublingPrefixCode n) :=
  (measurable_bernoulliPrefixProjection n).comp measurable_doublingBinaryCode

/-- Package the finite prefix code as a simple function so its law can
be compared directly with partition entropies. -/
private noncomputable def modOneDoublingPrefixSimpleFunc (n : ℕ+) :
    SimpleFunc UnitAddCircle (Fin n → Bool) where
  toFun := modOneDoublingPrefixCode n
  measurableSet_fiber' := fun s ↦ measurable_modOneDoublingPrefixCode n (measurableSet_singleton s)
  finite_range' := Set.toFinite _

/-- One chart step for the doubling map, still viewed in `[0,1)`. -/
private noncomputable def modOneDoublingChartStep (x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) :
    Set.Ico (0 : ℝ) ((0 : ℝ) + 1) :=
  AddCircle.equivIco (1 : ℝ) 0 (doubling ((x : ℝ) : UnitAddCircle))

/-- Applying the `[0,1)` chart after one doubling step returns to the
same circle point. -/
private theorem modOneDoublingChartStep_coe
    (x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) :
    (((modOneDoublingChartStep x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ) : UnitAddCircle) =
      doubling ((x : ℝ) : UnitAddCircle) := by
  -- Proof comment: `equivIco` is the inverse of the quotient map on `UnitAddCircle`.
  change (((AddCircle.equivIco (1 : ℝ) 0
      (doubling ((x : ℝ) : UnitAddCircle)) : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ) :
        UnitAddCircle) = doubling ((x : ℝ) : UnitAddCircle)
  exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply
    (doubling ((x : ℝ) : UnitAddCircle))

/-- The first binary digit of a chart point records membership in the
right half of `[0,1)`. -/
private theorem chartFirstDigit_eq_true_iff_rightHalf
    (x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) :
    finTwoEquiv (Real.digits (x : ℝ) 2 0) = true ↔ (x : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  -- Proof comment: specialize the already-proved digit/right-half equivalence at time `0` and
  -- simplify the chart of the represented circle point.
  have hx : (x : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by simpa using x.2
  simpa only [Function.iterate_zero_apply, coe_mem_rightHalf_iff hx] using
    (modOneDoublingDigit_eq_rightHalf_iff x 0)

/-- On the left half of `[0,1)`, one doubling step doubles the chart
coordinate. -/
private theorem modOneDoublingChartStep_eq_two_mul_of_lt_half
    (x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) (hx : (x : ℝ) < 1 / 2) :
    ((modOneDoublingChartStep x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ) = 2 * (x : ℝ) := by
  have hmem : 2 * (x : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
    constructor
    · nlinarith [x.2.1]
    · nlinarith [hx]
  -- Proof comment: on the left half, the fractional part formula for the charted doubling step
  -- stays inside `[0,1)`, so `Int.fract` is the identity.
  change (AddCircle.equivIco (1 : ℝ) 0
      ((doubling^[1]) ((x : ℝ) : UnitAddCircle)) : ℝ) = 2 * (x : ℝ)
  rw [equivIco_modOneDoubling_iterate_eq_fract_pow_mul 1 x]
  simpa using (Int.fract_eq_self.2 hmem)

/-- On the right half of `[0,1)`, one doubling step subtracts `1`
after doubling the chart coordinate. -/
private theorem modOneDoublingChartStep_eq_two_mul_sub_one_of_half_le
    (x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) (hx : 1 / 2 ≤ (x : ℝ)) :
    ((modOneDoublingChartStep x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ) = 2 * (x : ℝ) - 1 := by
  have hmem : 2 * (x : ℝ) - 1 ∈ Set.Ico (0 : ℝ) 1 := by
    constructor
    · nlinarith [hx]
    · nlinarith [x.2.2]
  -- Proof comment: on the right half, the doubled chart value lies in `[1,2)`, so subtracting the
  -- integer part `1` gives the chart of the mod-one image.
  change (AddCircle.equivIco (1 : ℝ) 0
      ((doubling^[1]) ((x : ℝ) : UnitAddCircle)) : ℝ) = 2 * (x : ℝ) - 1
  rw [equivIco_modOneDoubling_iterate_eq_fract_pow_mul 1 x]
  calc
    Int.fract (2 * (x : ℝ)) = Int.fract (2 * (x : ℝ) - 1) := by
      simpa using (Int.fract_sub_natCast (2 * (x : ℝ)) 1).symm
    _ = 2 * (x : ℝ) - 1 := by
      simpa using (Int.fract_eq_self.2 hmem)

/-- After one doubling step, the later chart digits shift left by one
place. -/
private theorem modOneDoublingChartStep_digit_shift
    (x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) (m : ℕ) :
    finTwoEquiv (Real.digits
        ((modOneDoublingChartStep x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ) 2 m) =
      finTwoEquiv (Real.digits (x : ℝ) 2 (m + 1)) := by
  -- Proof comment: both sides encode the same right-half event, namely the `m`th iterate of the
  -- orbit started one step later.
  apply Bool.eq_iff_iff.mpr
  calc
    finTwoEquiv (Real.digits
        ((modOneDoublingChartStep x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ) 2 m) = true ↔
        ((doubling^[m])
            ((((modOneDoublingChartStep x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ) :
              UnitAddCircle))) ∈
          rightHalf := by
            exact modOneDoublingDigit_eq_rightHalf_iff (modOneDoublingChartStep x) m
    _ ↔ ((doubling^[m + 1]) ((x : ℝ) : UnitAddCircle)) ∈ rightHalf := by
      rw [modOneDoublingChartStep_coe, Function.iterate_succ_apply]
    _ ↔ finTwoEquiv (Real.digits (x : ℝ) 2 (m + 1)) = true := by
      symm
      exact modOneDoublingDigit_eq_rightHalf_iff x (m + 1)

/-- The left endpoint of the dyadic interval determined by a Boolean
prefix. -/
private def binaryPrefixLeftEndpoint : ∀ n : ℕ, (Fin n → Bool) → ℝ
  | 0, _ => 0
  | n + 1, w =>
      (if w 0 then (1 / 2 : ℝ) else 0) +
        binaryPrefixLeftEndpoint n (fun i : Fin n ↦ w i.succ) / 2

/-- Every dyadic prefix interval stays inside `[0, 1]`. -/
private theorem binaryPrefixLeftEndpoint_bounds :
    ∀ n : ℕ, ∀ w : Fin n → Bool,
      0 ≤ binaryPrefixLeftEndpoint n w ∧
        binaryPrefixLeftEndpoint n w + (1 / 2 : ℝ) ^ n ≤ 1
  | 0, _ => by
      -- Proof comment: the empty word corresponds to the whole unit interval.
      constructor
      · simp [binaryPrefixLeftEndpoint]
      · simp [binaryPrefixLeftEndpoint]
  | n + 1, w => by
      rcases binaryPrefixLeftEndpoint_bounds n (fun i : Fin n ↦ w i.succ) with ⟨ha, hb⟩
      by_cases h0 : w 0
      · -- Proof comment: the `true` branch prepends the right half `[1/2, 1)`.
        constructor
        · rw [binaryPrefixLeftEndpoint, ite_eq_left h0]
          positivity
        · rw [binaryPrefixLeftEndpoint, ite_eq_left h0, pow_succ]
          nlinarith
      · -- Proof comment: the `false` branch prepends the left half `[0, 1/2)`.
        constructor
        · rw [binaryPrefixLeftEndpoint, ite_eq_right h0]
          positivity
        · rw [binaryPrefixLeftEndpoint, ite_eq_right h0, pow_succ]
          nlinarith

/-- The dyadic interval cut out by a Boolean prefix has measure
`(1 / 2)^n`. -/
private theorem volume_binaryPrefixInterval (n : ℕ) (w : Fin n → Bool) :
    volume {x : unitInterval |
      binaryPrefixLeftEndpoint n w ≤ (x : ℝ) ∧
        (x : ℝ) < binaryPrefixLeftEndpoint n w + (1 / 2 : ℝ) ^ n} =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  rcases binaryPrefixLeftEndpoint_bounds n w with ⟨ha, hb⟩
  rw [unitInterval.volume_apply]
  have himage :
      ((↑) : unitInterval → ℝ) '' {x : unitInterval |
        binaryPrefixLeftEndpoint n w ≤ (x : ℝ) ∧
          (x : ℝ) < binaryPrefixLeftEndpoint n w + (1 / 2 : ℝ) ^ n} =
        Set.Ico (binaryPrefixLeftEndpoint n w)
          (binaryPrefixLeftEndpoint n w + (1 / 2 : ℝ) ^ n) := by
    -- Proof comment: once the endpoint bounds are known, coercing from `unitInterval` to `ℝ`
    -- identifies the subtype interval with the usual real half-open interval.
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      refine ⟨⟨y, ?_⟩, hy, rfl⟩
      constructor
      · linarith
      · linarith
  rw [himage, Real.volume_Ico]
  congr 1
  ring

/-- For a point of `[0,1)`, the first `n` binary digits equal `w`
exactly on the dyadic interval cut out by `w`. -/
private theorem chartPrefix_eq_iff_mem_binaryPrefixInterval :
    ∀ n : ℕ, ∀ w : Fin n → Bool, ∀ x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1),
      (∀ i : Fin n, finTwoEquiv (Real.digits (x : ℝ) 2 i) = w i) ↔
        binaryPrefixLeftEndpoint n w ≤ (x : ℝ) ∧
          (x : ℝ) < binaryPrefixLeftEndpoint n w + (1 / 2 : ℝ) ^ n
  | 0, _, x => by
      simpa [binaryPrefixLeftEndpoint, zero_add] using x.2
  | n + 1, w, x => by
      let wTail : Fin n → Bool := fun i ↦ w i.succ
      rcases binaryPrefixLeftEndpoint_bounds n wTail with ⟨hTailLo, hTailHi⟩
      constructor
      · intro hx
        by_cases h0 : w 0
        · have hx0 : finTwoEquiv (Real.digits (x : ℝ) 2 0) = true := by
            simpa [h0] using hx 0
          have hxHalf : (1 / 2 : ℝ) ≤ (x : ℝ) :=
            (chartFirstDigit_eq_true_iff_rightHalf x).1 hx0 |>.1
          have hxTail :
              ∀ i : Fin n,
                finTwoEquiv
                    (Real.digits
                      ((modOneDoublingChartStep x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ) 2 i) =
                  wTail i := by
            intro i
            simpa [wTail] using (modOneDoublingChartStep_digit_shift x i).trans (hx i.succ)
          have hstep :=
            (chartPrefix_eq_iff_mem_binaryPrefixInterval n wTail (modOneDoublingChartStep x)).1 hxTail
          rw [modOneDoublingChartStep_eq_two_mul_sub_one_of_half_le x hxHalf] at hstep
          rw [binaryPrefixLeftEndpoint, ite_eq_left h0, pow_succ]
          constructor <;> nlinarith
        · have hxHalf : (x : ℝ) < 1 / 2 := by
            have hxFalse : finTwoEquiv (Real.digits (x : ℝ) 2 0) = false := by
              simpa [h0] using hx 0
            have hxNotMem : ¬ (x : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 := by
              exact (chartFirstDigit_eq_true_iff_rightHalf x).not.mp (by simpa using hxFalse)
            have hxlt1 : (x : ℝ) < 1 := by
              simpa [zero_add] using x.2.2
            by_contra hxGe
            exact hxNotMem ⟨le_of_not_gt hxGe, hxlt1⟩
          have hxTail :
              ∀ i : Fin n,
                finTwoEquiv
                    (Real.digits
                      ((modOneDoublingChartStep x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ) 2 i) =
                  wTail i := by
            intro i
            simpa [wTail] using (modOneDoublingChartStep_digit_shift x i).trans (hx i.succ)
          have hstep :=
            (chartPrefix_eq_iff_mem_binaryPrefixInterval n wTail (modOneDoublingChartStep x)).1 hxTail
          rw [modOneDoublingChartStep_eq_two_mul_of_lt_half x hxHalf] at hstep
          rw [binaryPrefixLeftEndpoint, ite_eq_right h0, pow_succ]
          constructor <;> nlinarith
      · intro hx
        by_cases h0 : w 0
        · have hxHalf : (1 / 2 : ℝ) ≤ (x : ℝ) := by
            rw [binaryPrefixLeftEndpoint, ite_eq_left h0, pow_succ] at hx
            nlinarith [hx.1, hTailLo]
          have hstep :
              binaryPrefixLeftEndpoint n wTail ≤
                  (((modOneDoublingChartStep x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ)) ∧
                (((modOneDoublingChartStep x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ)) <
                  binaryPrefixLeftEndpoint n wTail + (1 / 2 : ℝ) ^ n := by
            rw [modOneDoublingChartStep_eq_two_mul_sub_one_of_half_le x hxHalf]
            rw [binaryPrefixLeftEndpoint, ite_eq_left h0, pow_succ] at hx
            constructor <;> nlinarith
          have hxTail :=
            (chartPrefix_eq_iff_mem_binaryPrefixInterval n wTail (modOneDoublingChartStep x)).2 hstep
          refine Fin.cases ?_ ?_
          · simpa [h0, zero_add] using
              (chartFirstDigit_eq_true_iff_rightHalf x).2 ⟨hxHalf, by simpa [zero_add] using x.2.2⟩
          · intro i
            simpa [wTail] using (modOneDoublingChartStep_digit_shift x i).symm.trans (hxTail i)
        · have hxHalf : (x : ℝ) < 1 / 2 := by
            rw [binaryPrefixLeftEndpoint, ite_eq_right h0, pow_succ] at hx
            nlinarith [hx.2, hTailHi]
          have hstep :
              binaryPrefixLeftEndpoint n wTail ≤
                  (((modOneDoublingChartStep x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ)) ∧
                (((modOneDoublingChartStep x : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ)) <
                  binaryPrefixLeftEndpoint n wTail + (1 / 2 : ℝ) ^ n := by
            rw [modOneDoublingChartStep_eq_two_mul_of_lt_half x hxHalf]
            rw [binaryPrefixLeftEndpoint, ite_eq_right h0, pow_succ] at hx
            constructor <;> nlinarith
          have hxTail :=
            (chartPrefix_eq_iff_mem_binaryPrefixInterval n wTail (modOneDoublingChartStep x)).2 hstep
          refine Fin.cases ?_ ?_
          · have hxFalse : finTwoEquiv (Real.digits (x : ℝ) 2 0) = false := by
              by_cases hx0 : finTwoEquiv (Real.digits (x : ℝ) 2 0) = true
              · exfalso
                exact not_lt_of_ge ((chartFirstDigit_eq_true_iff_rightHalf x).1 hx0).1 hxHalf
              · cases hbool : finTwoEquiv (Real.digits (x : ℝ) 2 0) <;> simp_all
            simpa [h0] using hxFalse
          · intro i
            simpa [wTail] using (modOneDoublingChartStep_digit_shift x i).symm.trans (hxTail i)

/-- Away from the endpoint `1`, a canonical binary prefix cuts out
the corresponding dyadic interval. -/
private theorem canonicalPrefixFiber_ae_eq_binaryPrefixInterval (n : ℕ) (w : Fin n → Bool) :
    {x : unitInterval | ∀ i : Fin n, Real.binaryDigits x i = w i} =ᵐ[volume]
      {x : unitInterval |
        binaryPrefixLeftEndpoint n w ≤ (x : ℝ) ∧
          (x : ℝ) < binaryPrefixLeftEndpoint n w + (1 / 2 : ℝ) ^ n} := by
  have hne_one : ∀ᵐ x : unitInterval ∂volume, (x : ℝ) ≠ 1 := by
    rw [ae_iff]
    simpa using (measure_singleton (1 : unitInterval))
  filter_upwards [hne_one] with x hx1
  let xIco : Set.Ico (0 : ℝ) ((0 : ℝ) + 1) := ⟨(x : ℝ), by
    constructor
    · exact x.2.1
    · exact lt_of_le_of_ne (by simpa [zero_add] using x.2.2) (by simpa [zero_add] using hx1)⟩
  have hprefix :
      (∀ i : Fin n, Real.binaryDigits x i = w i) ↔
        (∀ i : Fin n, finTwoEquiv (Real.digits (xIco : ℝ) 2 i) = w i) := by
    constructor
    · intro hxPrefix i
      simpa [Real.binaryDigits, hx1, xIco] using hxPrefix i
    · intro hxPrefix i
      simpa [Real.binaryDigits, hx1, xIco] using hxPrefix i
  simpa [xIco] using!
    hprefix.trans (chartPrefix_eq_iff_mem_binaryPrefixInterval n w xIco)

/-- Finite prefixes of the fair Bernoulli sequence are uniformly
distributed on Boolean words. -/
private theorem fairBernoulliPrefixLaw_eq_uniform (n : ℕ+) :
    Measure.map (fun ω : ℕ → Bool ↦ fun i : Fin n ↦ ω i) ProbabilityTheory.binaryDigitMeasure =
      (PMF.uniformOnFintype (Fin n → Bool)).toMeasure := by
  rw [ProbabilityTheory.binaryDigitMeasure]
  rw [Measure.map_map (measurable_bernoulliPrefixProjection n) Real.measurable_binaryDigits]
  have hprefixMeas :
      Measurable (fun x : unitInterval ↦ fun i : Fin n ↦ Real.binaryDigits x i) := by
    exact (measurable_bernoulliPrefixProjection n).comp Real.measurable_binaryDigits
  refine Measure.ext_of_singleton ?_
  intro w
  change (Measure.map
      (fun x : unitInterval ↦ fun i : Fin n ↦ Real.binaryDigits x i) volume)
      ({w} : Set (Fin n → Bool)) =
    (PMF.uniformOnFintype (Fin n → Bool)).toMeasure ({w} : Set (Fin n → Bool))
  rw [Measure.map_apply hprefixMeas (measurableSet_singleton w)]
  have hfiber :
      {x : unitInterval | ∀ i : Fin n, Real.binaryDigits x i = w i} =ᵐ[volume]
        {x : unitInterval |
          binaryPrefixLeftEndpoint n w ≤ (x : ℝ) ∧
            (x : ℝ) < binaryPrefixLeftEndpoint n w + (1 / 2 : ℝ) ^ (n : ℕ)} :=
    canonicalPrefixFiber_ae_eq_binaryPrefixInterval n w
  calc
    volume (((fun x : unitInterval ↦ fun i : Fin n ↦ Real.binaryDigits x i) ⁻¹'
        ({w} : Set (Fin n → Bool)))) =
        volume {x : unitInterval | ∀ i : Fin n, Real.binaryDigits x i = w i} := by
          congr 1
          ext x
          constructor
          · intro hx i
            exact congrFun hx i
          · intro hx
            funext i
            exact hx i
    _ = volume {x : unitInterval |
          binaryPrefixLeftEndpoint n w ≤ (x : ℝ) ∧
            (x : ℝ) < binaryPrefixLeftEndpoint n w + (1 / 2 : ℝ) ^ (n : ℕ)} := by
          exact measure_congr hfiber
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n : ℕ)) := volume_binaryPrefixInterval (n : ℕ) w
    _ = (PMF.uniformOnFintype (Fin n → Bool)).toMeasure ({w} : Set (Fin n → Bool)) := by
          simp [PMF.uniformOnFintype_apply, ENNReal.inv_pow]

/-- The first `n` bits of the doubling itinerary are uniformly
distributed. -/
private theorem modOneDoublingPrefixLaw_eq_uniform (n : ℕ+) :
    Measure.map (modOneDoublingPrefixCode n) volume =
      (PMF.uniformOnFintype (Fin n → Bool)).toMeasure := by
  -- Proof comment: truncate the full Bernoulli itinerary law to the first `n` coordinates and
  -- invoke the corresponding finite-prefix law of the fair Bernoulli measure.
  calc
    Measure.map (modOneDoublingPrefixCode n) volume =
        Measure.map (fun ω : ℕ → Bool ↦ fun i : Fin n ↦ ω i)
          (Measure.map doublingBinaryCode volume) := by
            symm
            exact Measure.map_map (measurable_bernoulliPrefixProjection n)
              measurable_doublingBinaryCode (μ := volume)
    _ = Measure.map (fun ω : ℕ → Bool ↦ fun i : Fin n ↦ ω i)
          ProbabilityTheory.binaryDigitMeasure := by
            rw [map_doublingBinaryCode_eq_binaryDigitMeasure]
    _ = (PMF.uniformOnFintype (Fin n → Bool)).toMeasure :=
          fairBernoulliPrefixLaw_eq_uniform n

/-- The explicit Boolean prefix code is the coordinatewise relabeling
of the transparent block code of the two-half partition. -/
private theorem modOneDoublingPrefixSimpleFunc_eq_label_prefixBlockCode (n : ℕ+) :
    (modOneDoublingPrefixSimpleFunc n : UnitAddCircle → Fin n → Bool) =
      fun z ↦ halfPartitionWordLabel n
        (blockCode doubling measurePreserving_doubling.measurable
          halfPartition n z) := by
  classical
  funext z i
  let y : UnitAddCircle := (doubling^[i]) z
  change (if y ∈ rightHalf then true else false) =
    halfPartitionAtomToBool (halfPartition.toSimpleFunc y)
  exact Bool.eq_iff_iff.mpr (by
    rw [halfPartitionAtomToBool_toSimpleFunc_eq_true_iff]
    by_cases hy : y ∈ rightHalf <;> simp [hy])

/-- The entropy of a uniform Boolean word of length `n` is `n * log 2`,
so the normalized value equals the entropy of the fair two-point law. -/
private theorem uniformBoolWordEntropyNormalized (n : ℕ+) :
    entropy (PMF.uniformOnFintype (Fin n → Bool)) * (((n : ℕ) : EReal)⁻¹) =
      entropy (PMF.uniformOnFintype (Fin 2)) := by
  have hwords :
      entropy (PMF.uniformOnFintype (Fin n → Bool)) =
        (Real.log (Fintype.card (Fin n → Bool)) : EReal) := by
    simpa using (entropy_uniformOfFintype_eq_log_card (E := Fin n → Bool))
  have htwo :
      entropy (PMF.uniformOnFintype (Fin 2)) =
        (Real.log (Fintype.card (Fin 2)) : EReal) := by
    simpa using (entropy_uniformOfFintype_eq_log_card (E := Fin 2))
  rw [hwords, htwo]
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ (n : ℕ) := by
    simp
  simp only [hcard, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    EReal.coe_mul, EReal.coe_natCast]
  have hn_bot : (((n : ℕ) : EReal)) ≠ ⊥ := EReal.natCast_ne_bot (n : ℕ)
  have hn_top : (((n : ℕ) : EReal)) ≠ ⊤ := EReal.natCast_ne_top (n : ℕ)
  have hn_zero : (((n : ℕ) : EReal)) ≠ 0 := by
    exact_mod_cast n.ne_zero
  have hdiv : (((n : ℕ) : EReal) / ((n : ℕ) : EReal)) = 1 :=
    EReal.div_self hn_bot hn_top hn_zero
  calc
    (((n : ℕ) : EReal) * ((Real.log 2 : ℝ) : EReal)) * (((n : ℕ) : EReal)⁻¹) =
        (((n : ℕ) : EReal) / ((n : ℕ) : EReal)) * ((Real.log 2 : ℝ) : EReal) := by
      rw [EReal.div_eq_inv_mul]
      ac_rfl
    _ = ((Real.log 2 : ℝ) : EReal) := by
      rw [hdiv, one_mul]

/-- The two-half partition is generating because the full right-half
itinerary reconstructs the circle point via `Real.fromBinary`. -/
theorem halfPartition_isGenerator_doubling :
    MeasurableFinpartition.IsGenerator doubling halfPartition := by
  classical
  let G : Set (Set UnitAddCircle) :=
    ⋃ n : ℕ, Set.range fun A : halfPartition.parts ↦
      (doubling^[n]) ⁻¹' ((A.1 : Subtype (MeasurableSet : Set UnitAddCircle → Prop)) :
        Set UnitAddCircle)
  let mAmbient : MeasurableSpace UnitAddCircle := inferInstance
  have hAmbient : MeasurableSpace.generateFrom G ≤ mAmbient := by
    refine MeasurableSpace.generateFrom_le ?_
    intro s hs
    rcases Set.mem_iUnion.mp hs with ⟨n, hs⟩
    rcases Set.mem_range.mp hs with ⟨A, rfl⟩
    exact A.1.2.preimage (Measurable.iterate measurePreserving_doubling.measurable n)
  let A : Subtype (MeasurableSet[mAmbient] : Set UnitAddCircle → Prop) :=
    ⟨rightHalf, measurableSet_rightHalf⟩
  have hA : A ∈ halfPartition.parts := (mem_parts_halfPartition_iff A).2 (Or.inl rfl)
  let mGenerated : MeasurableSpace UnitAddCircle := MeasurableSpace.generateFrom G
  have hcode : Measurable[mGenerated, inferInstance] doublingBinaryCode := by
    letI : MeasurableSpace UnitAddCircle := mGenerated
    refine Measurable.of_eval ?_
    intro n
    let s : Set UnitAddCircle := (doubling^[n]) ⁻¹' rightHalf
    have hs_mem : s ∈ G :=
      Set.mem_iUnion.mpr ⟨n, Set.mem_range.mpr ⟨⟨A, hA⟩, rfl⟩⟩
    have hs : MeasurableSet[mGenerated] s := MeasurableSpace.measurableSet_generateFrom hs_mem
    exact (measurable_const.piecewise hs measurable_const :
      Measurable[mGenerated, inferInstance]
        (s.piecewise (fun _ : UnitAddCircle ↦ true) fun _ ↦ false))
  have hdecode :
      Measurable[mGenerated, mAmbient] (fun z : UnitAddCircle ↦
        (((Real.fromBinary (doublingBinaryCode z) : unitInterval) : ℝ) : UnitAddCircle)) :=
    (AddCircle.measurable_mk'.comp measurable_subtype_coe).comp (Real.measurable_fromBinary.comp hcode)
  have hid : Measurable[mGenerated, mAmbient] (id : UnitAddCircle → UnitAddCircle) := by
    change Measurable[mGenerated, mAmbient] (fun z : UnitAddCircle ↦ z)
    simpa only [doublingBinaryCode_decode] using hdecode
  have hGenerated : mAmbient ≤ mGenerated := by
    simpa only [MeasurableSpace.comap_id] using hid.comap_le
  exact le_antisymm hAmbient hGenerated

/-- Every positive-length block of the half partition for doubling has normalized entropy
equal to the Shannon entropy of the uniform two-point law. -/
theorem halfPartition_blockEntropyNormalized_doubling (n : ℕ+) :
    (halfPartition.block doubling
        measurePreserving_doubling.measurable n).partitionEntropy volume *
      (((n : ℕ) : EReal)⁻¹) =
        entropy (PMF.uniformOnFintype (Fin 2)) := by
  classical
  let g : SimpleFunc UnitAddCircle (Fin n → halfPartition.parts) :=
    blockCode doubling measurePreserving_doubling.measurable halfPartition n
  let label := halfPartitionWordLabel n
  let q := modOneDoublingPrefixSimpleFunc n
  let μg : Measure (Fin n → halfPartition.parts) := Measure.map g volume
  let μq : Measure (Fin n → Bool) := Measure.map q volume
  let pg := Measure.toPMF μg (h := Measure.isProbabilityMeasure_map g.measurable.aemeasurable)
  let pq := Measure.toPMF μq (h := Measure.isProbabilityMeasure_map q.measurable.aemeasurable)
  have hblock :
      (halfPartition.block doubling measurePreserving_doubling.measurable n).partitionEntropy
        volume = entropy pg := by
    rw [block_eq_ofSimpleFunc_blockCode measurePreserving_doubling.measurable halfPartition n]
    exact partitionEntropy_ofSimpleFunc_eq_entropy_law volume g
  have hfactor : (q : UnitAddCircle → Fin n → Bool) = label ∘ g :=
    modOneDoublingPrefixSimpleFunc_eq_label_prefixBlockCode n
  have hlabel : Measurable label := Measurable.of_discrete
  have hmap : pq = pg.map label := by
    apply PMF.toMeasure_injective
    dsimp only [pq, pg]
    rw [Measure.toPMF_toMeasure, ← PMF.toMeasure_map _ _ hlabel, Measure.toPMF_toMeasure]
    exact (congrArg (fun f : UnitAddCircle → Fin n → Bool ↦ Measure.map f volume) hfactor).trans
      (Measure.map_map hlabel g.measurable).symm
  have huniform : pq = PMF.uniformOnFintype (Fin n → Bool) := by
    apply PMF.toMeasure_injective
    dsimp only [pq]
    rw [Measure.toPMF_toMeasure]
    exact modOneDoublingPrefixLaw_eq_uniform n
  have hEntropy : entropy pg = entropy (PMF.uniformOnFintype (Fin n → Bool)) := by
    rw [← huniform, hmap]
    exact (PMF.entropy_map_eq_of_injective pg label (halfPartitionWordLabel_injective n)).symm
  rw [hblock, hEntropy]
  exact uniformBoolWordEntropyNormalized n

/-- The uniform two-point entropy is the infimum of the normalized block entropies
of the half partition for doubling, since each block has this value. -/
private theorem modOneDoublingHalfPartition_dynamicalEntropy_eq_entropy_uniformFinTwo :
    h(volume, doubling, measurePreserving_doubling.measurable;
      halfPartition) = entropy (PMF.uniformOnFintype (Fin 2)) := by
  -- Proof comment: once every normalized block entropy is the same constant, the defining infimum
  -- of dynamical entropy collapses to that singleton value.
  rw [MeasurableFinpartition.dynamicalEntropy_def]
  have hrange :
      Set.range
          (fun n : ℕ+ ↦
            (halfPartition.block doubling
                measurePreserving_doubling.measurable n).partitionEntropy volume *
              (((n : ℕ) : EReal)⁻¹)) =
        {entropy (PMF.uniformOnFintype (Fin 2))} := by
    -- Proof comment: the previous helper shows that every point of the range is the same entropy
    -- constant.
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      simp [halfPartition_blockEntropyNormalized_doubling n]
    · intro hx
      simp at hx
      subst hx
      refine ⟨1, ?_⟩
      simpa using halfPartition_blockEntropyNormalized_doubling 1
  rw [hrange, sInf_singleton]

/-- The dyadic coding identifies the entropy of the doubling map with the entropy of the fair
binary Bernoulli shift. -/
theorem kolmogorovSinai_doubling_eq_entropy_uniformFinTwo :
    h(volume, doubling, measurePreserving_doubling.measurable) =
      entropy (PMF.uniformOnFintype (Fin 2)) := by
  rw [MeasurableFinpartition.kolmogorovSinai_eq_dynamicalEntropy_of_isGenerator
    volume measurePreserving_doubling halfPartition halfPartition_isGenerator_doubling]
  exact modOneDoublingHalfPartition_dynamicalEntropy_eq_entropy_uniformFinTwo

/-- The Kolmogorov–Sinai entropy of mod-one doubling with standard circle volume is `log 2`. -/
theorem kolmogorovSinai_doubling_eq_log_two :
    h(volume, doubling, measurePreserving_doubling.measurable) =
      ((Real.log 2 : ℝ) : EReal) := by
  rw [kolmogorovSinai_doubling_eq_entropy_uniformFinTwo]
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    (entropy_uniformOfFintype_eq_log_card (E := Fin 2))

end UnitAddCircle
