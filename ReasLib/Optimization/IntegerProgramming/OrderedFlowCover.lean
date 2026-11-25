/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Embedding.Basic

@[expose] public section

variable {n : ℕ}

namespace OrderedFlowCover

/-- `enumerates C coverOrder` means that the range of the embedding
`coverOrder : Fin C.card ↪ Fin n` is exactly the finite cover `C`. -/
def enumerates
    (C : Finset (Fin n)) (coverOrder : Fin C.card ↪ Fin n) : Prop :=
  Set.range coverOrder = (↑C : Set (Fin n))

/-- The one-based coefficient sequence along `coverOrder`, with value zero at index zero
and at every index greater than `C.card`. -/
def weight
    (C : Finset (Fin n)) (a : Fin n → ℝ) (coverOrder : Fin C.card ↪ Fin n) : ℕ → ℝ
  | 0 => 0
  | h + 1 =>
      if hh : h < C.card then a (coverOrder ⟨h, hh⟩) else 0

/-- At an in-range position `h + 1`, the weight equals `a` evaluated at the `h`-th
entry of `coverOrder`. -/
theorem weight_succ
    (C : Finset (Fin n)) (a : Fin n → ℝ) (coverOrder : Fin C.card ↪ Fin n)
    {h : ℕ} (hh : h < C.card) :
    weight C a coverOrder (h + 1) = a (coverOrder ⟨h, hh⟩) := by
  simp [weight, hh]

/-- The partial sums `μ_h = a_{j_1} + ⋯ + a_{j_h}` of the one-based, zero-padded
coefficient sequence along `coverOrder`, recursively accumulated from zero. -/
def partialSum
    (C : Finset (Fin n)) (a : Fin n → ℝ) (coverOrder : Fin C.card ↪ Fin n) : ℕ → ℝ
  | 0 => 0
  | h + 1 =>
      partialSum C a coverOrder h +
        weight C a coverOrder (h + 1)

/-- Consecutive partial sums differ by the next coefficient:
`μ_{h+1} = μ_h + a_{j_{h+1}}`, including the zero-padded positions. -/
theorem partialSum_succ
    (C : Finset (Fin n)) (a : Fin n → ℝ) (coverOrder : Fin C.card ↪ Fin n) (h : ℕ) :
    partialSum C a coverOrder (h + 1) =
      partialSum C a coverOrder h +
        weight C a coverOrder (h + 1) := by
  rfl

/-- `isCutIndex a C coverOrder lam r` means that `r` lies between one and `C.card`,
its weight strictly exceeds `lam`, and all later weights through `C.card` are at most `lam`. -/
def isCutIndex
    (a : Fin n → ℝ) (C : Finset (Fin n)) (coverOrder : Fin C.card ↪ Fin n)
    (lam : ℝ) (r : ℕ) : Prop :=
  1 ≤ r ∧
    r ≤ C.card ∧
      lam < weight C a coverOrder r ∧
        ∀ h, r < h → h ≤ C.card → weight C a coverOrder h ≤ lam

end OrderedFlowCover

end
