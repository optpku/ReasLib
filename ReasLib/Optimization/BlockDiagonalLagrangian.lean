/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Push
public import ReasLib.Data.Finset.PiSup
public import ReasLib.Optimization.DantzigWolfe

/-!
# Lagrangian relaxation with block-diagonal constraints

Dualizing the coupling inequalities separates the binary maximization
over the finite feasible pattern sets of the blocks. At a fixed
nonnegative multiplier, the relaxation value is the multiplier paired
with the coupling right-hand side plus the sum of the block suprema for
the reduced objectives. Values in `WithBot ℝ` account for empty pattern
sets. The dual value is the infimum of the separated expression over
nonnegative multipliers.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 8.5.
-/

open scoped BigOperators Matrix

@[expose] public section

namespace BlockDiagonalLagrangian

variable {p q : ℕ}
variable {n m : Fin p → ℕ}

/-- The finite set `Q_j` of binary patterns satisfying the block constraints `B_j x^j ≤ b^j`. -/
noncomputable def patterns
    (B : (j : Fin p) → Matrix (Fin (m j)) (Fin (n j)) ℝ)
    (b : (j : Fin p) → Fin (m j) → ℝ)
    (j : Fin p) : Finset (Fin (n j) → Bool) :=
  @Finset.filter _ (fun x ↦ B j *ᵥ (bool_entry ∘ x) ≤ b j)
    (Classical.decPred _) Finset.univ

/-- Membership in `patterns B b j` is exactly the block inequality
`B_j x^j ≤ b^j` for the corresponding binary pattern. -/
theorem mem_patterns_iff
    (B : (j : Fin p) → Matrix (Fin (m j)) (Fin (n j)) ℝ)
    (b : (j : Fin p) → Fin (m j) → ℝ)
    (j : Fin p)
    (x : Fin (n j) → Bool) :
    x ∈ patterns B b j ↔
      B j *ᵥ (bool_entry ∘ x) ≤ b j := by
  simp [patterns]

/-- The reduced `j`th block objective `(c^j - λ D_j) v` evaluated at a binary pattern `v`. -/
noncomputable def reducedObjective
    (D : (j : Fin p) → Matrix (Fin q) (Fin (n j)) ℝ)
    (c : (j : Fin p) → Fin (n j) → ℝ)
    (lam : Fin q → ℝ)
    (j : Fin p)
    (v : Fin (n j) → Bool) : ℝ :=
  (∑ i, c j i * bool_entry (v i)) -
    lam ⬝ᵥ (fun k ↦ ∑ i, D j k i * bool_entry (v i))

/-- The `j`th block contribution `max_{v ∈ Q_j} (c^j - λ D_j) v`, represented as the supremum of
the reduced block objective over `Q_j`. The codomain `WithBot ℝ` records the value `⊥` when the
block set `Q_j` is empty. -/
noncomputable def blockValue
    (B : (j : Fin p) → Matrix (Fin (m j)) (Fin (n j)) ℝ)
    (b : (j : Fin p) → Fin (m j) → ℝ)
    (D : (j : Fin p) → Matrix (Fin q) (Fin (n j)) ℝ)
    (c : (j : Fin p) → Fin (n j) → ℝ)
    (lam : Fin q → ℝ)
    (j : Fin p) : WithBot ℝ :=
  sSup
    ((fun v ↦ ((reducedObjective D c lam j v : ℝ) : WithBot ℝ)) ''
      (patterns B b j : Set (Fin (n j) → Bool)))

/-- `blockValue B b D c λ j` unfolds to the supremum of the reduced
objective over the `j`th block set `Q_j`. -/
theorem blockValue_eq_sSup
    (B : (j : Fin p) → Matrix (Fin (m j)) (Fin (n j)) ℝ)
    (b : (j : Fin p) → Fin (m j) → ℝ)
    (D : (j : Fin p) → Matrix (Fin q) (Fin (n j)) ℝ)
    (c : (j : Fin p) → Fin (n j) → ℝ)
    (lam : Fin q → ℝ)
    (j : Fin p) :
    blockValue B b D c lam j =
      sSup
        ((fun v ↦ ((reducedObjective D c lam j v : ℝ) : WithBot ℝ)) ''
          (patterns B b j : Set (Fin (n j) → Bool))) := rfl

/-- The product set `∏_j Q_j` of feasible block patterns. -/
noncomputable def feasibleFamily
    (B : (j : Fin p) → Matrix (Fin (m j)) (Fin (n j)) ℝ)
    (b : (j : Fin p) → Fin (m j) → ℝ) : Set ((j : Fin p) → Fin (n j) → Bool) :=
  Set.pi Set.univ fun j ↦ (patterns B b j : Set (Fin (n j) → Bool))

/-- Membership in `feasibleFamily B b` means that every block component lies in the
corresponding feasible binary-pattern set `Q_j`. -/
theorem mem_feasibleFamily_iff
    (B : (j : Fin p) → Matrix (Fin (m j)) (Fin (n j)) ℝ)
    (b : (j : Fin p) → Fin (m j) → ℝ)
    (x : (j : Fin p) → Fin (n j) → Bool) :
    x ∈ feasibleFamily B b ↔
      ∀ j, x j ∈ patterns B b j := by
  simp [feasibleFamily]

/-- The feasible block family is the dependent product finset of the block pattern sets
viewed as a set. -/
theorem feasibleFamily_eq_piFinset
    (B : (j : Fin p) → Matrix (Fin (m j)) (Fin (n j)) ℝ)
    (b : (j : Fin p) → Fin (m j) → ℝ) :
    feasibleFamily B b =
      (Fintype.piFinset (patterns B b) : Set ((j : Fin p) → Fin (n j) → Bool)) :=
  (Fintype.coe_piFinset (patterns B b)).symm

/-- The Lagrangian relaxation value obtained by dualizing the complicating constraints
`∑_j D_j x^j ≤ d` while keeping each block inside `Q_j`. -/
noncomputable def relaxationValue
    (B : (j : Fin p) → Matrix (Fin (m j)) (Fin (n j)) ℝ)
    (b : (j : Fin p) → Fin (m j) → ℝ)
    (D : (j : Fin p) → Matrix (Fin q) (Fin (n j)) ℝ)
    (d : Fin q → ℝ)
    (c : (j : Fin p) → Fin (n j) → ℝ)
    (lam : Fin q → ℝ) : WithBot ℝ :=
  sSup
    ((fun x ↦ ((((lam ⬝ᵥ d) + ∑ j, reducedObjective D c lam j (x j)) : ℝ) :
      WithBot ℝ)) ''
      feasibleFamily B b)

/-- `relaxationValue B b D d c λ` unfolds to the supremum of the
penalized objective over the product family `∏_j Q_j`. -/
theorem relaxationValue_eq_sSup
    (B : (j : Fin p) → Matrix (Fin (m j)) (Fin (n j)) ℝ)
    (b : (j : Fin p) → Fin (m j) → ℝ)
    (D : (j : Fin p) → Matrix (Fin q) (Fin (n j)) ℝ)
    (d : Fin q → ℝ)
    (c : (j : Fin p) → Fin (n j) → ℝ)
    (lam : Fin q → ℝ) :
    relaxationValue B b D d c lam =
      sSup
        ((fun x ↦ ((((lam ⬝ᵥ d) + ∑ j, reducedObjective D c lam j (x j)) : ℝ) :
          WithBot ℝ)) ''
          feasibleFamily B b) := rfl

/-- When `Q_j` is nonempty, the block value is the finite real maximum of the reduced
block objective over `Q_j`, coerced to `WithBot ℝ`. -/
theorem blockValue_eq_coe_sup'
    (B : (j : Fin p) → Matrix (Fin (m j)) (Fin (n j)) ℝ)
    (b : (j : Fin p) → Fin (m j) → ℝ)
    (D : (j : Fin p) → Matrix (Fin q) (Fin (n j)) ℝ)
    (c : (j : Fin p) → Fin (n j) → ℝ)
    (lam : Fin q → ℝ)
    (j : Fin p)
    (hQj : (patterns B b j).Nonempty) :
    blockValue B b D c lam j =
      (((patterns B b j).sup' hQj
          (reducedObjective D c lam j) : ℝ) : WithBot ℝ) := by
  -- A finite nonempty supremum in `WithBot ℝ` is the coercion of the corresponding real maximum.
  have hcoerced :
      (((patterns B b j).sup' hQj
          (reducedObjective D c lam j) : ℝ) : WithBot ℝ) =
        (patterns B b j).sup' hQj
          (fun v ↦ ((reducedObjective D c lam j v : ℝ) : WithBot ℝ)) := by
    rw [Finset.coe_sup' (s := patterns B b j) (H := hQj)
      (f := reducedObjective D c lam j), Finset.sup'_eq_sup hQj]
    rfl
  calc
    blockValue B b D c lam j
        = (patterns B b j).sup' hQj
            (fun v ↦ ((reducedObjective D c lam j v : ℝ) : WithBot ℝ)) := by
            rw [blockValue_eq_sSup]
            symm
            exact Finset.sup'_eq_csSup_image (s := patterns B b j) hQj
              (fun v ↦ ((reducedObjective D c lam j v : ℝ) : WithBot ℝ))
    _ = (((patterns B b j).sup' hQj
          (reducedObjective D c lam j) : ℝ) : WithBot ℝ) := by
          symm
          exact hcoerced

/-- When every `Q_j` is nonempty, the relaxation value is the finite real maximum of the
penalized objective over the dependent product of the block pattern sets, coerced to `WithBot ℝ`. -/
theorem relaxationValue_eq_coe_sup'
    (B : (j : Fin p) → Matrix (Fin (m j)) (Fin (n j)) ℝ)
    (b : (j : Fin p) → Fin (m j) → ℝ)
    (D : (j : Fin p) → Matrix (Fin q) (Fin (n j)) ℝ)
    (d : Fin q → ℝ)
    (c : (j : Fin p) → Fin (n j) → ℝ)
    (lam : Fin q → ℝ)
    (hQ : ∀ j, (patterns B b j).Nonempty) :
    relaxationValue B b D d c lam =
      (((Fintype.piFinset (patterns B b)).sup'
          (Fintype.piFinset_nonempty.2 hQ)
          (fun x ↦ (lam ⬝ᵥ d) + ∑ j, reducedObjective D c lam j (x j)) : ℝ) :
        WithBot ℝ) := by
  -- Rewrite the feasible family as a finite product finset before collapsing the `sSup` to `sup'`.
  have hPi : (Fintype.piFinset (patterns B b)).Nonempty :=
    Fintype.piFinset_nonempty.2 hQ
  have hcoerced :
      (((Fintype.piFinset (patterns B b)).sup' hPi
          (fun x ↦ (lam ⬝ᵥ d) + ∑ j,
            reducedObjective D c lam j (x j)) : ℝ) : WithBot ℝ) =
        (Fintype.piFinset (patterns B b)).sup' hPi
          (fun x ↦ (((lam ⬝ᵥ d) + ∑ j,
            reducedObjective D c lam j (x j) : ℝ) : WithBot ℝ)) := by
    rw [Finset.coe_sup' (s := Fintype.piFinset (patterns B b)) (H := hPi)
      (f := fun x ↦ (lam ⬝ᵥ d) + ∑ j,
        reducedObjective D c lam j (x j)), Finset.sup'_eq_sup hPi]
    rfl
  calc
    relaxationValue B b D d c lam
        = (Fintype.piFinset (patterns B b)).sup' hPi
            (fun x ↦ (((lam ⬝ᵥ d) + ∑ j, reducedObjective D c lam j (x j) : ℝ) :
              WithBot ℝ)) := by
            rw [relaxationValue_eq_sSup,
              feasibleFamily_eq_piFinset]
            symm
            exact Finset.sup'_eq_csSup_image (s := Fintype.piFinset (patterns B b))
              hPi (fun x ↦ (((lam ⬝ᵥ d) + ∑ j,
                reducedObjective D c lam j (x j) : ℝ) : WithBot ℝ))
    _ = (((Fintype.piFinset (patterns B b)).sup'
          (Fintype.piFinset_nonempty.2 hQ)
          (fun x ↦ (lam ⬝ᵥ d) + ∑ j, reducedObjective D c lam j (x j)) : ℝ) :
          WithBot ℝ) := by
          symm
          exact hcoerced

/-- At any fixed multiplier `λ`, the block-diagonal relaxation value is the constant
`λ d` plus the sum of the independent block maxima `max_{v ∈ Q_j} (c^j - λ D_j) v`.
An empty block gives value `⊥`. -/
theorem relaxationValue_eq_sum_blockValues
    (B : (j : Fin p) → Matrix (Fin (m j)) (Fin (n j)) ℝ)
    (b : (j : Fin p) → Fin (m j) → ℝ)
    (D : (j : Fin p) → Matrix (Fin q) (Fin (n j)) ℝ)
    (d : Fin q → ℝ)
    (c : (j : Fin p) → Fin (n j) → ℝ)
    (lam : Fin q → ℝ) :
    relaxationValue B b D d c lam =
      ((lam ⬝ᵥ d : ℝ) : WithBot ℝ) +
        ∑ j, blockValue B b D c lam j := by
  classical
  by_cases hQ : ∀ j, (patterns B b j).Nonempty
  · -- In the nonempty case, blockwise maximizers attain the product maximum.
    calc
      relaxationValue B b D d c lam
          = ((((lam ⬝ᵥ d) + ∑ j, (patterns B b j).sup' (hQ j)
                (reducedObjective D c lam j)) : ℝ) : WithBot ℝ) := by
              rw [relaxationValue_eq_coe_sup' (B := B) (b := b)
                (D := D) (d := d) (c := c) (lam := lam) hQ]
              rw [Fintype.sup'_piFinset_add_sum (patterns B b) hQ (lam ⬝ᵥ d)
                (fun j ↦ reducedObjective D c lam j)]
      _ = ((lam ⬝ᵥ d : ℝ) : WithBot ℝ) +
            ∑ j, (((patterns B b j).sup' (hQ j)
              (reducedObjective D c lam j) : ℝ) : WithBot ℝ) := by
            simp
      _ = ((lam ⬝ᵥ d : ℝ) : WithBot ℝ) +
            ∑ j, blockValue B b D c lam j := by
            have hblock :
                ∀ j, (((patterns B b j).sup' (hQ j)
                  (reducedObjective D c lam j) : ℝ) : WithBot ℝ) =
                    blockValue B b D c lam j := by
              intro j
              symm
              exact blockValue_eq_coe_sup' (B := B) (b := b)
                (D := D) (c := c) (lam := lam) (j := j) (hQj := hQ j)
            simp [hblock]
  · -- If one block set is empty, then both the product family and the corresponding block value
    -- are empty, so both sides collapse to `⊥`.
    push Not at hQ
    rcases hQ with ⟨j0, hj0Empty⟩
    have hPiEmpty : Fintype.piFinset (patterns B b) = ∅ := by
      exact Fintype.piFinset_eq_empty.2 ⟨j0, hj0Empty⟩
    have hj0Bot : blockValue B b D c lam j0 = ⊥ := by
      -- The empty block contributes no feasible reduced objective values.
      rw [blockValue_eq_sSup, hj0Empty]
      simp
    have hsumBot : ∑ j, blockValue B b D c lam j = ⊥ := by
      exact WithBot.sum_eq_bot_iff.2 ⟨j0, Finset.mem_univ j0, hj0Bot⟩
    calc
      relaxationValue B b D d c lam = ⊥ := by
        -- The whole product family is empty as soon as one block family is empty.
        rw [relaxationValue_eq_sSup,
          feasibleFamily_eq_piFinset, hPiEmpty]
        simp
      _ = ((lam ⬝ᵥ d : ℝ) : WithBot ℝ) +
            ∑ j, blockValue B b D c lam j := by
          rw [hsumBot]
          simp

/-- The Lagrangian dual value `z_LD`, represented as the infimum of the block-diagonal relaxation
values over all nonnegative multiplier vectors `λ`. -/
noncomputable def dualValue
    (B : (j : Fin p) → Matrix (Fin (m j)) (Fin (n j)) ℝ)
    (b : (j : Fin p) → Fin (m j) → ℝ)
    (D : (j : Fin p) → Matrix (Fin q) (Fin (n j)) ℝ)
    (d : Fin q → ℝ)
    (c : (j : Fin p) → Fin (n j) → ℝ) : WithBot ℝ :=
  sInf
    ((fun lam : Fin q → ℝ ↦ relaxationValue B b D d c lam) ''
      Set.Ici (0 : Fin q → ℝ))

/-- `dualValue B b D d c` unfolds to the infimum of the block-diagonal
relaxation values over all nonnegative multipliers `λ`. -/
theorem dualValue_eq_sInf
    (B : (j : Fin p) → Matrix (Fin (m j)) (Fin (n j)) ℝ)
    (b : (j : Fin p) → Fin (m j) → ℝ)
    (D : (j : Fin p) → Matrix (Fin q) (Fin (n j)) ℝ)
    (d : Fin q → ℝ)
    (c : (j : Fin p) → Fin (n j) → ℝ) :
    dualValue B b D d c =
      sInf
        ((fun lam : Fin q → ℝ ↦ relaxationValue B b D d c lam) ''
          Set.Ici (0 : Fin q → ℝ)) := rfl

/-- For a binary block-diagonal problem with block constraints `B_j x^j ≤ b^j` and coupling
constraints `∑_j D_j x^j ≤ d`, the Lagrangian dual value is the infimum over nonnegative
multipliers `λ` of `λ d + ∑_j max_{v ∈ Q_j} (c^j - λ D_j) v`, where `Q_j` is the feasible
pattern set in block `j`. -/
theorem dualValue_eq_sInf_sum_blockValues
    (B : (j : Fin p) → Matrix (Fin (m j)) (Fin (n j)) ℝ)
    (b : (j : Fin p) → Fin (m j) → ℝ)
    (D : (j : Fin p) → Matrix (Fin q) (Fin (n j)) ℝ)
    (d : Fin q → ℝ)
    (c : (j : Fin p) → Fin (n j) → ℝ) :
    dualValue B b D d c =
      sInf
        ((fun lam : Fin q → ℝ ↦
            ((lam ⬝ᵥ d : ℝ) : WithBot ℝ) +
              ∑ j, blockValue B b D c lam j) ''
          Set.Ici (0 : Fin q → ℝ)) := by
  simp [dualValue,
    relaxationValue_eq_sum_blockValues]

end BlockDiagonalLagrangian
