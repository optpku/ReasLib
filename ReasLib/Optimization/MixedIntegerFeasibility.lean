/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.InformationTheory.EncodingSize
public import ReasLib.Optimization.FeasibleRegion
public import ReasLib.Optimization.Problems.Decision
public import Mathlib.Data.Matrix.Mul

/-!
# Mixed-integer linear feasibility as a decision problem

An instance asks whether a rational system `A x + G y ≤ b` admits a
nonnegative integer vector `x` and a nonnegative real vector `y`. The
encoding size sums the sizes of the rows of both matrices and the right-hand
side. The decision problem answers yes exactly when the mixed-integer
feasible set is nonempty.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Section 1.3.
-/

open scoped BigOperators Matrix

@[expose] public section

namespace MixedIntegerLinearFeasibility

/-- A rational nonnegative mixed-integer linear feasibility instance consists of rational matrices
`A`, `G`, and a rational right-hand side `b` describing the system `A x + G y ≤ b` with
`x ∈ ℤ_+^n` and `y ∈ ℝ_+^p`. -/
structure Instance where
  m : ℕ
  n : ℕ
  p : ℕ
  A : Matrix (Fin m) (Fin n) ℚ
  G : Matrix (Fin m) (Fin p) ℚ
  b : Fin m → ℚ

namespace Instance

/-- Build a mixed-integer linear feasibility instance from the rational system data `(A, G, b)`. -/
def ofSystem {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ)
    (b : Fin m → ℚ) : Instance where
  m := m
  n := n
  p := p
  A := A
  G := G
  b := b

/-- The encoding size of a mixed-integer linear feasibility instance is the sum of the encoding
sizes of the rows of `A`, the rows of `G`, and the entries of `b`. -/
def encodingSize (I : Instance) : ℕ :=
  (∑ i, EncodingSize.rationalVector (I.A i)) +
    (∑ i, EncodingSize.rationalVector (I.G i)) +
    EncodingSize.rationalVector I.b

/-- Expanding `I.encodingSize` gives the rowwise contributions of `A` and `G` together with the
right-hand side contribution from `b`. -/
theorem encodingSize_eq (I : Instance) :
    I.encodingSize =
      (∑ i, EncodingSize.rationalVector (I.A i)) +
        (∑ i, EncodingSize.rationalVector (I.G i)) +
        EncodingSize.rationalVector I.b :=
  rfl

/-- A mixed-integer linear feasibility instance is feasible when the corresponding mixed-integer
linear set is nonempty. -/
def hasFeasiblePoint (I : Instance) : Prop :=
  Set.Nonempty (rationalMixedIntegerLinearSet I.A I.G I.b)

/-- A mixed-integer linear feasibility instance is feasible exactly when its canonical mixed-integer
linear set is nonempty. -/
theorem hasFeasiblePoint_iff_nonempty_rationalMixedIntegerLinearSet (I : Instance) :
    I.hasFeasiblePoint ↔ Set.Nonempty (rationalMixedIntegerLinearSet I.A I.G I.b) :=
  Iff.rfl

/-- Expanding `I.hasFeasiblePoint` recovers the existential over a nonnegative integral vector `x`
and a nonnegative real vector `y` satisfying the cast linear system. -/
theorem hasFeasiblePoint_iff (I : Instance) :
    I.hasFeasiblePoint ↔
      ∃ x : Fin I.n → ℤ,
        ∃ y : Fin I.p → ℝ,
          0 ≤ x ∧
            0 ≤ y ∧
            (I.A.map (Rat.castHom ℝ)) *ᵥ (fun i ↦ (x i : ℝ)) + (I.G.map (Rat.castHom ℝ)) *ᵥ y ≤
              fun i ↦ (I.b i : ℝ) := by
  constructor
  · rintro ⟨xy, hxy⟩
    rw [mem_rationalMixedIntegerLinearSet_iff] at hxy
    rcases hxy with ⟨hineq, hx_nonneg, hy_nonneg, hx_integral⟩
    let x : Fin I.n → ℤ := fun i ↦ Classical.choose (hx_integral i)
    have hx_cast : xy.1 = fun i ↦ (x i : ℝ) := by
      funext i
      exact Classical.choose_spec (hx_integral i)
    refine ⟨x, xy.2, ?_, hy_nonneg, ?_⟩
    · intro i
      have hxi : (0 : ℝ) ≤ (x i : ℝ) := by
        simpa [hx_cast] using hx_nonneg i
      exact_mod_cast hxi
    · simpa [hx_cast] using hineq
  · rintro ⟨x, y, hx_nonneg, hy_nonneg, hineq⟩
    refine ⟨((fun i ↦ (x i : ℝ)), y), ?_⟩
    rw [mem_rationalMixedIntegerLinearSet_iff]
    refine ⟨hineq, ?_, hy_nonneg, ?_⟩
    · intro i
      change (0 : ℝ) ≤ (x i : ℝ)
      exact_mod_cast hx_nonneg i
    · intro i
      exact ⟨x i, rfl⟩

end Instance

/-- The canonical decision problem asking whether a rational nonnegative mixed-integer linear
feasibility instance admits a feasible point. -/
noncomputable def decisionProblem : DecisionProblem :=
  DecisionProblem.ofYesSet Instance.encodingSize { I | I.hasFeasiblePoint }

/-- The Boolean answer of `decisionProblem` is true exactly when the underlying mixed-integer
system has a feasible point. -/
theorem decisionProblem_answer_eq_true_iff (I : Instance) :
    decisionProblem.answer I = true ↔ I.hasFeasiblePoint := by
  simp [decisionProblem]

end MixedIntegerLinearFeasibility
