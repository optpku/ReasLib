/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin

/-!
# Finite stick breaking

The mass at each coordinate is the current break proportion multiplied by
the product of the earlier residual proportions. A terminal break of one
assigns the full remainder to the last coordinate. The head-tail recursion
expresses the later masses as the masses of the shorter construction scaled
by the first residual proportion.

The module also embeds finite inputs and outputs in real sequences by zero
padding and proves measurability of these maps.
-/

public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ProbabilityTheory

/-- A finite stick-breaking input vector extended by the terminal value `1`. -/
@[expose] def appendTerminalOne {n : ℕ} (v : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.lastCases (1 : ℝ) v

-- Proof sketch: unfold `appendTerminalOne`; it is defined by `Fin.lastCases`, so it agrees
-- with `v` on the nonterminal coordinates and takes the value `1` at the terminal coordinate.
/-- The extension used for finite GEM stick breaking is obtained by adjoining the terminal value
`1` to the input vector. -/
theorem appendTerminalOne_def {n : ℕ} (v : Fin n → ℝ) :
    appendTerminalOne v = Fin.lastCases (1 : ℝ) v := by
  -- This is exactly the defining equation of `appendTerminalOne`.
  rfl

/-- The finite stick-breaking map sending break proportions, with a terminal factor already
included, to the associated mass vector. -/
@[expose] def finiteStickBreaking {n : ℕ} (v : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦ (∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j < i), (1 - v j)) * v i

-- Proof sketch: unfold `finiteStickBreaking`; the `i`th mass is defined as the product of
-- the earlier residual factors `1 - v j` multiplied by the `i`th break proportion.
/-- The finite stick-breaking mass at coordinate `i` is the product of all previous residual
factors times the `i`th break proportion. -/
theorem finiteStickBreaking_apply {n : ℕ} (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    finiteStickBreaking v i =
      (∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j < i), (1 - v j)) * v i := by
  -- The coordinate formula is the definition of `finiteStickBreaking`.
  rfl

/-- After dropping the head coordinate, the successor coordinates of
the extended input agree with the extended shifted tail input. -/
private theorem appendTerminalOne_succ_eq_tail {m : ℕ} (v : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) :
    appendTerminalOne v i.succ =
      appendTerminalOne (fun j : Fin m ↦ v j.succ) i := by
  -- Proof comment: nonterminal tail coordinates are read from the shifted input, while the
  -- terminal coordinate is `1` on both sides.
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · calc
      appendTerminalOne v j.castSucc.succ = v j.succ := by
        change Fin.lastCases (1 : ℝ) v j.castSucc.succ = v j.succ
        rw [show j.castSucc.succ = j.succ.castSucc by rw [Fin.succ_castSucc]]
        rw [Fin.lastCases_castSucc]
      _ = appendTerminalOne (fun k : Fin m ↦ v k.succ) j.castSucc := by
        change v j.succ = Fin.lastCases (1 : ℝ) (fun k : Fin m ↦ v k.succ) j.castSucc
        rw [Fin.lastCases_castSucc]
  · calc
      appendTerminalOne v (Fin.last m).succ = (1 : ℝ) := by
        change Fin.lastCases (1 : ℝ) v (Fin.last (m + 1)) = (1 : ℝ)
        rw [Fin.lastCases_last]
      _ = appendTerminalOne (fun j : Fin m ↦ v j.succ) (Fin.last m) := by
        change (1 : ℝ) = Fin.lastCases (1 : ℝ) (fun j : Fin m ↦ v j.succ) (Fin.last m)
        rw [Fin.lastCases_last]

/-- The predecessor residual product below a successor coordinate
splits into the head residual factor and the shifted tail predecessor product. -/
private theorem stickBreakingPredecessorProd_succ {m : ℕ} (v : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) :
    ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) ↦ j < i.succ), (1 - appendTerminalOne v j)
      =
        (1 - v 0) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j < i),
            (1 - appendTerminalOne (fun k : Fin m ↦ v k.succ) j) := by
  let succEmb : Fin (m + 1) ↪ Fin (m + 2) := ⟨Fin.succ, Fin.succ_injective _⟩
  have hfull :
      Finset.univ.filter (fun j : Fin (m + 2) ↦ j < i.succ) = Finset.Iio i.succ := by
    ext j
    simp [Finset.mem_Iio]
  have htail :
      Finset.univ.filter (fun j : Fin (m + 1) ↦ j < i) = Finset.Iio i := by
    ext j
    simp [Finset.mem_Iio]
  have hsplit :
      Finset.Iio i.succ = insert 0 ((Finset.Iio i).map succEmb) := by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro j
      simp [succEmb]
  have hzero :
      (0 : Fin (m + 2)) ∉ (Finset.Iio i).map succEmb := by
    simp [succEmb]
  have hzero_apply : appendTerminalOne v 0 = v 0 := by
    change Fin.lastCases (1 : ℝ) v ((0 : Fin (m + 1)).castSucc) = v 0
    rw [Fin.lastCases_castSucc]
  -- Proof comment: the predecessor set of a successor index is `{0}` together with the successor
  -- image of the tail predecessor set.
  rw [hfull, hsplit, Finset.prod_insert hzero, Finset.prod_map, htail]
  rw [hzero_apply]
  refine congrArg ((1 - v 0) * ·) ?_
  refine Finset.prod_congr rfl ?_
  intro j hj
  simpa [succEmb] using appendTerminalOne_succ_eq_tail (v := v) j

/-- After adjoining a terminal break of `1`, the first mass is the first break, and the
remaining masses are the tail stick-breaking masses scaled by the first residual. -/
theorem finiteStickBreaking_appendTerminalOne_cons {m : ℕ} (v : Fin (m + 1) → ℝ) :
    finiteStickBreaking (appendTerminalOne v) =
      Fin.cons (v 0)
        (fun i ↦ (1 - v 0) *
          finiteStickBreaking (appendTerminalOne (fun j : Fin m ↦ v j.succ)) i) := by
  ext j
  refine Fin.cases ?_ ?_ j
  · -- Proof comment: the first stick-breaking mass is exactly the head proportion.
    rw [finiteStickBreaking_apply]
    change (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) ↦ j < 0), (1 - appendTerminalOne v j)) *
        appendTerminalOne v 0 = v 0
    have hhead : appendTerminalOne v 0 = v 0 := by
      change Fin.lastCases (1 : ℝ) v ((0 : Fin (m + 1)).castSucc) = v 0
      rw [Fin.lastCases_castSucc]
    rw [hhead]
    simp
  · intro i
    -- Split the predecessor product into the head residual and the shifted tail product.
    rw [finiteStickBreaking_apply, Fin.cons_succ, finiteStickBreaking_apply]
    rw [stickBreakingPredecessorProd_succ (v := v) i, appendTerminalOne_succ_eq_tail (v := v) i,
      mul_assoc]

/-- The sequence of finite stick-breaking masses obtained by appending a terminal break of
value `1` to `v` and padding the masses after coordinate `n` with zeros. -/
def paddedFiniteStickBreaking (n : ℕ) (v : Fin n → ℝ) : ℕ → ℝ :=
  fun k ↦
    if hk : k < n + 1 then
      finiteStickBreaking (appendTerminalOne v) ⟨k, hk⟩
    else
      0

-- Proof sketch: unfold `paddedFiniteStickBreaking`; below the cutoff `n + 1` it is
-- the finite stick-breaking map with terminal value `1`, and afterwards it is zero.
/-- The padded finite stick-breaking sequence agrees with the finite
stick-breaking map on the first `n + 1` coordinates and vanishes afterwards. -/
theorem paddedFiniteStickBreaking_apply
    (n : ℕ) (v : Fin n → ℝ) (k : ℕ) :
    paddedFiniteStickBreaking n v k =
      if hk : k < n + 1 then
        finiteStickBreaking (appendTerminalOne v) ⟨k, hk⟩
      else
        0 := by
  -- The finite stick-breaking sequence is defined by this cutoff at `n + 1`.
  rfl

/-- Adjoining the terminal value `1` is measurable on the finite
product space. -/
theorem measurable_appendTerminalOne {n : ℕ} :
    Measurable (appendTerminalOne : (Fin n → ℝ) → Fin (n + 1) → ℝ) := by
  rw [measurable_pi_iff]
  intro i
  -- Check the terminal coordinate and the inherited coordinates separately.
  refine Fin.lastCases ?_ ?_ i
  · simp [appendTerminalOne_def]
  · intro j
    simpa [appendTerminalOne_def] using
      (measurable_pi_apply j : Measurable fun v : Fin n → ℝ ↦ v j)

/-- The padded finite stick-breaking map is measurable. -/
theorem measurable_paddedFiniteStickBreaking (n : ℕ) :
    Measurable (paddedFiniteStickBreaking n : (Fin n → ℝ) → ℕ → ℝ) := by
  rw [measurable_pi_iff]
  intro k
  by_cases hk : k < n + 1
  · have hBranch :
        Measurable fun v : Fin n → ℝ ↦
          finiteStickBreaking (appendTerminalOne v) ⟨k, hk⟩ := by
      -- Expand one coordinate into a finite product of measurable coordinate evaluations.
      simpa [finiteStickBreaking_apply] using!
        ((Finset.measurable_prod _ fun j _ ↦
            measurable_const.sub
              ((measurable_pi_apply j).comp measurable_appendTerminalOne)).mul
          ((measurable_pi_apply ⟨k, hk⟩).comp measurable_appendTerminalOne))
    -- Below the cutoff the map is exactly the finite stick-breaking coordinate.
    simpa [paddedFiniteStickBreaking_apply, hk] using hBranch
  · -- Above the cutoff the coordinate is constantly zero.
    simpa [paddedFiniteStickBreaking_apply, hk] using
      (measurable_const : Measurable fun _ : Fin n → ℝ ↦ (0 : ℝ))

/-- Extend `v : Fin n → ℝ` to a sequence by adjoining `1` at coordinate `n` and padding the
remaining coordinates with zeros. -/
def padStickBreakingInput (n : ℕ) : (Fin n → ℝ) → ℕ → ℝ :=
  fun v k ↦
    if hk : k < n then
      v ⟨k, hk⟩
    else if hkn : k = n then
      1
    else
      0

/-- The embedded input agrees with the original finite coordinate below
the cutoff `n`. -/
theorem padStickBreakingInput_apply_lt
    {n : ℕ} (v : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    padStickBreakingInput n v k = v ⟨k, hk⟩ := by
  -- below the cutoff the embedding simply reads off the original finite coordinate.
  simp [padStickBreakingInput, hk]

/-- The embedded input takes the terminal value `1` at coordinate `n`. -/
theorem padStickBreakingInput_apply_eq
    {n : ℕ} (v : Fin n → ℝ) :
    padStickBreakingInput n v n = 1 := by
  -- the middle branch of the embedding inserts the terminal value `1`.
  simp [padStickBreakingInput]

/-- The embedded input vanishes strictly after coordinate `n`. -/
theorem padStickBreakingInput_apply_gt
    {n : ℕ} (v : Fin n → ℝ) {k : ℕ} (hk : n < k) :
    padStickBreakingInput n v k = 0 := by
  -- once the finite stick-breaking coordinates are exhausted, the embedding pads
  -- the remaining tail with zeros.
  have hkn : ¬ k = n := by omega
  simp [padStickBreakingInput, Nat.not_lt.mpr hk.le, hkn]

/-- The finite input embedding is measurable. -/
theorem measurable_padStickBreakingInput (n : ℕ) :
    Measurable (padStickBreakingInput n : (Fin n → ℝ) → ℕ → ℝ) := by
  rw [measurable_pi_iff]
  intro k
  by_cases hk : k < n
  · -- below the cutoff the coordinate map is just projection to `⟨k, hk⟩`.
    have hcoord : Measurable fun v : Fin n → ℝ ↦ v (⟨k, hk⟩ : Fin n) :=
      measurable_pi_apply (⟨k, hk⟩ : Fin n)
    simpa [padStickBreakingInput, hk] using hcoord
  · by_cases hkn : k = n
    · -- the terminal coordinate is the constant `1`.
      simpa [padStickBreakingInput, hk, hkn] using
        (measurable_const : Measurable fun _ : Fin n → ℝ ↦ (1 : ℝ))
    · -- the tail coordinates are constantly `0`.
      simpa [padStickBreakingInput, hk, hkn] using
        (measurable_const : Measurable fun _ : Fin n → ℝ ↦ (0 : ℝ))

/-- If every finite input coordinate lies in `[0,1]`, then the embedded
sequence lies in the compact cube `Set.pi Set.univ (fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1)`. -/
theorem padStickBreakingInput_mem_unitCube
    {n : ℕ} {v : Fin n → ℝ}
    (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1) :
    padStickBreakingInput n v ∈
      Set.pi Set.univ (fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1) := by
  -- the embedding preserves the original `[0,1]` coordinates, inserts `1`, and
  -- pads the tail with `0`, so every coordinate still lies in the unit interval.
  intro k hk
  by_cases hlt : k < n
  · simpa [padStickBreakingInput, hlt] using hv ⟨k, hlt⟩
  · by_cases hkn : k = n
    · simpa [padStickBreakingInput, hlt, hkn]
    · simpa [padStickBreakingInput, hlt, hkn]

end ProbabilityTheory
