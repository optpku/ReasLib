/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.InformationTheory.Coding.PrefixCode
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Ternary Morse coding for German letter frequencies

This file encodes the 26 Latin letters using dot, dash, and a terminating
pause. The pause makes the ternary Morse code prefix-free.

For the probability distribution given by the German letter frequency
table, the expected codeword length is exactly `3.4429` symbols and bounds
the base-three entropy from above.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace InformationTheory.Morse

/-- The 26 letters of the Latin alphabet used in the Morse-code table. -/
inductive Letter
  | A | B | C | D | E | F | G | H | I | J | K | L | M
  | N | O | P | Q | R | S | T | U | V | W | X | Y | Z
  deriving DecidableEq

/-- All letters in constructor order. -/
protected abbrev Letter.enumList : List Letter :=
  [.A, .B, .C, .D, .E, .F, .G, .H, .I, .J, .K, .L, .M,
   .N, .O, .P, .Q, .R, .S, .T, .U, .V, .W, .X, .Y, .Z]

protected theorem Letter.enumList_getElem?_ctorIdx_eq (a : Letter) :
    Letter.enumList[Letter.ctorIdx a]? = some a := by
  cases a <;> rfl

protected theorem Letter.enumList_nodup : Letter.enumList.Nodup := by
  apply List.Nodup.of_map Letter.ctorIdx
  have h : List.map Letter.ctorIdx Letter.enumList = List.range 26 := rfl
  exact h ▸ List.nodup_range

instance instFintypeLetter : Fintype Letter where
  elems := Finset.mk (Letter.enumList : Multiset Letter)
    (Multiset.coe_nodup.mpr Letter.enumList_nodup)
  complete a := by
    apply Finset.mem_mk.mpr
    apply Multiset.mem_coe.mpr
    exact List.mem_iff_getElem?.mpr ⟨Letter.ctorIdx a, Letter.enumList_getElem?_ctorIdx_eq a⟩

/-- The German letter frequencies in the Morse-code table, as extended nonnegative reals. -/
noncomputable def germanWeight : Letter → ENNReal
  | .A => 651 / 10000
  | .B => 189 / 10000
  | .C => 306 / 10000
  | .D => 508 / 10000
  | .E => 1740 / 10000
  | .F => 166 / 10000
  | .G => 301 / 10000
  | .H => 476 / 10000
  | .I => 755 / 10000
  | .J => 27 / 10000
  | .K => 121 / 10000
  | .L => 344 / 10000
  | .M => 253 / 10000
  | .N => 978 / 10000
  | .O => 251 / 10000
  | .P => 79 / 10000
  | .Q => 2 / 10000
  | .R => 7 / 100
  | .S => 727 / 10000
  | .T => 615 / 10000
  | .U => 435 / 10000
  | .V => 67 / 10000
  | .W => 189 / 10000
  | .X => 3 / 10000
  | .Y => 4 / 10000
  | .Z => 113 / 10000

/-- The Morse alphabet as an explicit finset for closed finite
computations. -/
private def letterFinset : Finset Letter :=
  { Letter.A, Letter.B, Letter.C, Letter.D, Letter.E, Letter.F,
    Letter.G, Letter.H, Letter.I, Letter.J, Letter.K, Letter.L,
    Letter.M, Letter.N, Letter.O, Letter.P, Letter.Q, Letter.R,
    Letter.S, Letter.T, Letter.U, Letter.V, Letter.W, Letter.X,
    Letter.Y, Letter.Z }

/-- The universal finset of Morse letters equals the explicit 26-letter enumeration. -/
private theorem univ_eq_letterFinset : (Finset.univ : Finset Letter) = letterFinset := by
  decide

-- Proof sketch: expand the finite sum over all 26 letters and check that the listed decimal
-- frequencies add up to `1`.
/-- The Morse-code frequency table defines a probability mass function on the alphabet. -/
theorem sum_germanWeight : ∑ a : Letter, germanWeight a = 1 := by
  have hsum :
      (∑ a : Letter, germanWeight a).toReal = 1 := by
    rw [ENNReal.toReal_sum]
    · rw [univ_eq_letterFinset]
      -- Expand the explicit 26-term real sum coming from the German frequency table.
      simp (disch := decide) only [letterFinset, Finset.sum_insert, Finset.sum_singleton]
      norm_num [germanWeight]
    · intro a ha
      cases a <;>
        exact ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  have hne : (∑ a : Letter, germanWeight a) ≠ ⊤ := by
    intro htop
    simp [htop] at hsum
  -- Compare after applying `toReal`, where the arithmetic becomes a closed rational identity.
  apply (ENNReal.toReal_eq_toReal_iff' hne ENNReal.one_ne_top).mp
  simpa only [ENNReal.toReal_one] using hsum

/-- The probability mass function on the Morse alphabet given by the German letter frequencies. -/
noncomputable def germanPMF : PMF Letter :=
  PMF.ofFintype germanWeight sum_germanWeight

/-- The PMF obtained from the German Morse weights evaluates to the
listed table entry at each letter. -/
@[simp] theorem germanPMF_apply (a : Letter) :
    germanPMF a = germanWeight a := by
  exact PMF.ofFintype_apply sum_germanWeight a

/-- The ternary Morse codewords, with `0 = dot`, `1 = dash`, and `2` the
terminating pause symbol. -/
def codeWord : Letter → List (Fin 3)
  | .A => [0, 1, 2]
  | .B => [1, 0, 0, 0, 2]
  | .C => [1, 0, 1, 0, 2]
  | .D => [1, 0, 0, 2]
  | .E => [0, 2]
  | .F => [0, 0, 1, 0, 2]
  | .G => [1, 1, 0, 2]
  | .H => [0, 0, 0, 0, 2]
  | .I => [0, 0, 2]
  | .J => [0, 1, 1, 1, 2]
  | .K => [1, 0, 1, 2]
  | .L => [0, 1, 0, 0, 2]
  | .M => [1, 1, 2]
  | .N => [1, 0, 2]
  | .O => [1, 1, 1, 2]
  | .P => [0, 1, 1, 0, 2]
  | .Q => [1, 1, 0, 1, 2]
  | .R => [0, 1, 0, 2]
  | .S => [0, 0, 0, 2]
  | .T => [1, 2]
  | .U => [0, 0, 1, 2]
  | .V => [0, 0, 0, 1, 2]
  | .W => [0, 1, 1, 2]
  | .X => [1, 0, 0, 1, 2]
  | .Y => [1, 0, 1, 1, 2]
  | .Z => [1, 1, 0, 0, 2]

/-- The Morse code is prefix-free once the terminating pause symbol is included. -/
theorem codeWord_prefix_free :
    Pairwise fun a b : Letter ↦ ¬ (codeWord a <+: codeWord b) := by
  simpa [Pairwise] using
    (show ∀ a b : Letter, a ≠ b → ¬ (codeWord a <+: codeWord b) by
      decide)

/-- The ternary Morse code as a prefix code over the digit alphabet `Fin 3`. -/
def code : PrefixCode (Fin 3) Letter where
  encode := codeWord
  prefix_free := codeWord_prefix_free

/-- The ternary Kraft weight attached to a Morse codeword is
`3^{-length}`. -/
private noncomputable def codeWeight (a : Letter) : ℝ :=
  ((1 / 3 : ℝ) ^ (codeWord a).length)

/-- The Morse code weights are strictly positive. -/
private theorem codeWeight_pos (a : Letter) : 0 < codeWeight a := by
  unfold codeWeight
  positivity

/-- The explicit ternary Kraft sum of the Morse code is at most `1`. -/
private theorem sum_codeWeight_le_one :
    (∑ a : Letter, codeWeight a) ≤ 1 := by
  rw [univ_eq_letterFinset]
  simp (disch := decide) only [letterFinset, Finset.sum_insert, Finset.sum_singleton]
  norm_num [codeWeight, codeWord]

-- Proof sketch: unfold `PrefixCode.expectedLength`, substitute the 26 values from the table, and
-- evaluate the resulting rational sum.
/-- The average ternary Morse-code length for the German frequency table is `3.4429`. -/
theorem averageLength_eq :
    code.expectedLength germanPMF = (34429 : ℝ) / 10000 := by
  -- Expand the expected length into the finite weighted sum over all letters.
  rw [PrefixCode.expectedLength_def]
  rw [univ_eq_letterFinset]
  -- Replace the PMF values and the codeword lengths by the explicit table entries.
  simp (disch := decide) only [letterFinset, Finset.sum_insert, Finset.sum_singleton]
  norm_num [germanPMF_apply, code, codeWord, germanWeight]

/-- For the German letter frequencies, the expected ternary Morse-code length is `3.4429`
and bounds the base-three entropy from above. -/
theorem averageLength_eq_and_entropy_le :
    code.expectedLength germanPMF = (34429 : ℝ) / 10000 ∧
      (germanPMF.entropyInBase (LogBase.ofNat 3 (by norm_num))).toReal ≤
        code.expectedLength germanPMF := by
  exact ⟨averageLength_eq,
    PrefixCode.entropyInBase_le_expectedLength_of_kraft 3 (by norm_num) germanPMF code
      sum_codeWeight_le_one⟩

end InformationTheory.Morse
