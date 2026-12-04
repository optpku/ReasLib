/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Algebra.BigOperators.Fin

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
