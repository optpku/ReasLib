/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.InfiniteRelaxation
public import ReasLib.Optimization.IntegerProgramming.ContinuousInfiniteRelaxation
import ReasLib.Algebra.Order.Archimedean
import ReasLib.Optimization.IntegerProgramming.CommonDenominator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gomory–Johnson mixed-integer infinite relaxations and their valid and minimal cuts. -/

public section

variable {q : ℕ}

open scoped IntegerVectorNotation

/-- Cast each coefficient of a finitely supported natural assignment on `ℝ^q` to an integer. -/
noncomputable abbrev nat_assignment_to_int_assignment (x : (Fin q → ℝ) →₀ ℕ) : (Fin q → ℝ) →₀ ℤ :=
  Finsupp.mapRange (fun n : ℕ ↦ (n : ℤ)) (by simp) x

/-- The widened integer coefficient at `r` is the natural coefficient at `r` cast to `ℤ`. -/
@[simp] theorem nat_assignment_to_int_assignment_apply
    (x : (Fin q → ℝ) →₀ ℕ) (r : Fin q → ℝ) :
    nat_assignment_to_int_assignment x r = (x r : ℤ) := by
  simp [nat_assignment_to_int_assignment]

/-- Apply the total map `Int.toNat` coefficientwise to a finitely supported integer
assignment on `ℝ^q`. -/
noncomputable abbrev int_assignment_to_nat_assignment (x : (Fin q → ℝ) →₀ ℤ) : (Fin q → ℝ) →₀ ℕ :=
  Finsupp.mapRange Int.toNat (by simp) x

/-- The natural coefficient at `r` is `Int.toNat` of the integer coefficient at `r`. -/
@[simp] theorem int_assignment_to_nat_assignment_apply
    (x : (Fin q → ℝ) →₀ ℤ) (r : Fin q → ℝ) :
    int_assignment_to_nat_assignment x r = Int.toNat (x r) := by
  simp [int_assignment_to_nat_assignment]

/-- If every integer coefficient is nonnegative, applying `Int.toNat` and casting back to
`ℤ` recovers the original assignment. -/
@[simp] theorem nat_assignment_to_int_assignment_int_assignment_to_nat_assignment
    {x : (Fin q → ℝ) →₀ ℤ} (hx : ∀ r, 0 ≤ x r) :
    nat_assignment_to_int_assignment (int_assignment_to_nat_assignment x) = x := by
  ext r
  simp [int_assignment_to_nat_assignment, nat_assignment_to_int_assignment, hx r]

/-- The Gomory–Johnson mixed-integer infinite relaxation `M_f`
consists of the finitely supported nonnegative integer and continuous coefficient families whose
weighted sum with `f` lies in the embedded lattice `ℤ^q ⊆ ℝ^q`. -/
@[expose] def mixed_integer_relaxation_set (f : Fin q → ℝ) :
    Set (((Fin q → ℝ) →₀ ℕ) × ((Fin q → ℝ) →₀ NNReal)) :=
  { xy |
    f + xy.1.sum (fun r n ↦ (n : ℝ) • r) + xy.2.sum (fun r a ↦ (a : ℝ) • r) ∈ ℤ^q }

/-- Membership in `mixed_integer_relaxation_set f` is exactly the balance equation of the
mixed-integer infinite relaxation `M_f`. -/
theorem mem_mixed_integer_relaxation_set_iff
    (f : Fin q → ℝ) (x : (Fin q → ℝ) →₀ ℕ) (y : (Fin q → ℝ) →₀ NNReal) :
    (x, y) ∈ mixed_integer_relaxation_set f ↔
      ∃ z : Fin q → ℤ,
        f + x.sum (fun r n ↦ (n : ℝ) • r) + y.sum (fun r a ↦ (a : ℝ) • r) =
          fun i ↦ (z i : ℝ) := by
  simpa [mixed_integer_relaxation_set, Function.comp_def] using
    (mem_integerVectors_iff
      (x := f + x.sum (fun r n ↦ (n : ℝ) • r) + y.sum (fun r a ↦ (a : ℝ) • r)))

/-- A unit integer assignment at `r` and a unit continuous assignment at `z - f - r`
are mixed-integer feasible at shift `f`, with balance equal to the real embedding of `z`. -/
theorem singleton_pair_mem_mixed_integer_relaxation_set
    {f : Fin q → ℝ} (r : Fin q → ℝ) (z : Fin q → ℤ) :
    (Finsupp.single r 1,
        Finsupp.single ((fun i ↦ (z i : ℝ)) - f - r) (1 : NNReal)) ∈
      mixed_integer_relaxation_set f := by
  rw [mem_mixed_integer_relaxation_set_iff]
  refine ⟨z, ?_⟩
  funext i
  simp [Pi.add_apply, Pi.sub_apply] <;> ring

/-- The one-column mixed-integer relaxation at shift `f` and direction `d` consists of a
nonnegative integer variable `z` and a continuous assignment `y` whose extension to the
mixed relaxation uses the integer assignment supported only at `d` with value `z`. -/
@[expose] def one_column_mixed_relaxation_set (f d : Fin q → ℝ) :
    Set (ℕ × ((Fin q → ℝ) →₀ NNReal)) :=
  {zy | (Finsupp.single d zy.1, zy.2) ∈ mixed_integer_relaxation_set f}

/-- Membership in the one-column slice means that the singleton integer assignment
with value `z` at `d` is mixed-feasible with the same continuous assignment `y`. -/
@[simp] theorem mem_one_column_mixed_relaxation_set_iff
    {f d : Fin q → ℝ} {z : ℕ} {y : (Fin q → ℝ) →₀ NNReal} :
    (z, y) ∈ one_column_mixed_relaxation_set f d ↔
      (Finsupp.single d z, y) ∈ mixed_integer_relaxation_set f :=
  Iff.rfl

/-- A scalar `lam` is valid in direction `d` if the inequality
`∑ r, ψ r * y r + lam * z ≥ 1` holds at every feasible one-column assignment `(z, y)`. -/
@[expose] def IsValidOneColumnCoefficient
    (f : Fin q → ℝ) (ψ : (Fin q → ℝ) → ℝ) (d : Fin q → ℝ) (lam : ℝ) : Prop :=
  ∀ {z : ℕ} {y : (Fin q → ℝ) →₀ NNReal},
    (z, y) ∈ one_column_mixed_relaxation_set f d →
      1 ≤ y.sum (fun r a ↦ ψ r * (a : ℝ)) + lam * (z : ℝ)

/-- A scalar `lam` is the least one-column coefficient if it is valid at shift `f` in
direction `d` with continuous coefficients `ψ`, and is at most every other valid scalar. -/
@[expose] def IsLeastOneColumnCoefficient
    (f : Fin q → ℝ) (ψ : (Fin q → ℝ) → ℝ) (d : Fin q → ℝ) (lam : ℝ) : Prop :=
  IsLeast {μ : ℝ | IsValidOneColumnCoefficient f ψ d μ} lam

namespace IsLeastOneColumnCoefficient

/-- A least one-column coefficient is valid for the same shift, direction, and continuous
coefficients. -/
theorem valid
    {f : Fin q → ℝ} {ψ : (Fin q → ℝ) → ℝ} {d : Fin q → ℝ} {lam : ℝ}
    (hlam : IsLeastOneColumnCoefficient f ψ d lam) :
    IsValidOneColumnCoefficient f ψ d lam :=
  hlam.1

/-- A least one-column coefficient is at most every valid scalar for the same one-column model. -/
theorem le
    {f : Fin q → ℝ} {ψ : (Fin q → ℝ) → ℝ} {d : Fin q → ℝ} {lam μ : ℝ}
    (hlam : IsLeastOneColumnCoefficient f ψ d lam)
    (hμ : IsValidOneColumnCoefficient f ψ d μ) :
    lam ≤ μ :=
  hlam.2 hμ

end IsLeastOneColumnCoefficient

/-- Erasing the integer mass at `r` and moving it to the continuous side at the translate `r + w`
preserves mixed-integer feasibility. -/
lemma eraseIntegerMassAddTranslate_mem_mixed_integer_relaxation_set
    {f : Fin q → ℝ}
    {x : (Fin q → ℝ) →₀ ℕ}
    {y : (Fin q → ℝ) →₀ NNReal}
    (r : Fin q → ℝ)
    (w : Fin q → ℤ)
    (hxy : (x, y) ∈ mixed_integer_relaxation_set f) :
    (x.erase r, y + Finsupp.single (fun i ↦ r i + (w i : ℝ)) (x r : NNReal)) ∈
      mixed_integer_relaxation_set f := by
  rw [mem_mixed_integer_relaxation_set_iff] at hxy ⊢
  rcases hxy with ⟨z, hz⟩
  refine ⟨fun i ↦ z i + (x r : ℤ) * w i, ?_⟩
  have hxdecomp : x = x.erase r + Finsupp.single r (x r) := by
    simpa using
      (Finsupp.update_eq_erase_add_single x r (x r))
  have hxsum :
      x.sum (fun s n ↦ (n : ℝ) • s) =
        (x.erase r).sum (fun s n ↦ (n : ℝ) • s) + (x r : ℝ) • r := by
    -- Split the integer assignment into the erased part and the single column at `r`.
    rw [hxdecomp, Finsupp.sum_add_index]
    · simp
    · intro s
      simp
    · intro s a b
      simp [Nat.cast_add, add_smul]
  have hysum :
      (y + Finsupp.single (fun i ↦ r i + (w i : ℝ)) (x r : NNReal)).sum
          (fun s a ↦ (a : ℝ) • s) =
        y.sum (fun s a ↦ (a : ℝ) • s) +
          (x r : ℝ) • (fun i ↦ r i + (w i : ℝ)) := by
    -- The added continuous singleton contributes exactly `(x r) • (r + w)`.
    rw [Finsupp.sum_add_index]
    · simp
    · intro s
      simp
    · intro s a b
      simp [NNReal.coe_add, add_smul]
  calc
    f + (x.erase r).sum (fun s n ↦ (n : ℝ) • s) +
        (y + Finsupp.single (fun i ↦ r i + (w i : ℝ)) (x r : NNReal)).sum
          (fun s a ↦ (a : ℝ) • s)
        =
          f + x.sum (fun s n ↦ (n : ℝ) • s) + y.sum (fun s a ↦ (a : ℝ) • s) +
            (x r : ℝ) • (fun i ↦ (w i : ℝ)) := by
              -- After the erase/single decompositions, the net balance shifts by `(x r) • w`.
              rw [hxsum, hysum]
              ext i
              simp [Pi.add_apply, Pi.smul_apply]
              ring
    _ = fun i ↦ ((z i : ℤ) : ℝ) + (x r : ℝ) * (w i : ℝ) := by
          -- Rewrite the original feasible balance through its lattice witness `z`.
          rw [hz]
          ext i
          simp [Pi.add_apply, Pi.smul_apply]
    _ = fun i ↦ ((z i + (x r : ℤ) * w i : ℤ) : ℝ) := by
          -- Coordinatewise, the extra shift is the integer vector `(x r) • w`.
          ext i
          rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]

/-- Transporting every integer column of a mixed-feasible point to the
continuous side along chosen integer translates produces a continuous-feasible point. -/
lemma transportIntegerMassToContinuousFeasible
    {f : Fin q → ℝ}
    {x : (Fin q → ℝ) →₀ ℕ}
    {y : (Fin q → ℝ) →₀ NNReal}
    (σ : (Fin q → ℝ) → (Fin q → ℤ))
    (hxy : (x, y) ∈ mixed_integer_relaxation_set f) :
    let yσ : (Fin q → ℝ) →₀ NNReal :=
      y + x.sum (fun r n ↦ Finsupp.single (fun i ↦ r i + (σ r i : ℝ)) (n : NNReal))
    yσ ∈ continuous_infinite_relaxation_feasible_set f := by
  classical
  let transported :
      ((Fin q → ℝ) →₀ ℕ) → ((Fin q → ℝ) →₀ NNReal) → Prop :=
    fun x y ↦
      ((0 : (Fin q → ℝ) →₀ ℕ),
        y + x.sum (fun r n ↦ Finsupp.single (fun i ↦ r i + (σ r i : ℝ)) (n : NNReal))) ∈
          mixed_integer_relaxation_set f
  have htransport :
      ∀ {x : (Fin q → ℝ) →₀ ℕ} {y : (Fin q → ℝ) →₀ NNReal},
        (x, y) ∈ mixed_integer_relaxation_set f → transported x y := by
    intro x y hxy
    induction x using Finsupp.induction generalizing y with
    | zero =>
      -- With no integer mass left, the transported continuous assignment is the original one.
      simpa [transported]
        using hxy
    | single_add r n x hr hn ih =>
      have hx_r : x r = 0 := by
        simpa [Finsupp.mem_support_iff] using hr
      have herase :
          (Finsupp.single r n + x).erase r = x := by
        ext s
        by_cases hs : s = r
        · subst hs
          simp [hx_r]
        · simp [hs]
      have hstep :
          (x, y + Finsupp.single (fun i ↦ r i + (σ r i : ℝ)) (n : NNReal)) ∈
            mixed_integer_relaxation_set f := by
        simpa [herase, hx_r]
          using
            (eraseIntegerMassAddTranslate_mem_mixed_integer_relaxation_set
              (x := Finsupp.single r n + x) (y := y) r (σ r) hxy)
      have htail :=
        ih
          (y := y + Finsupp.single (fun i ↦ r i + (σ r i : ℝ)) (n : NNReal))
          hstep
      have hsum :
          (Finsupp.single r n + x).sum
              (fun s m ↦ Finsupp.single (fun i ↦ s i + (σ s i : ℝ)) (m : NNReal)) =
            Finsupp.single (fun i ↦ r i + (σ r i : ℝ)) (n : NNReal) +
              x.sum (fun s m ↦ Finsupp.single (fun i ↦ s i + (σ s i : ℝ)) (m : NNReal)) := by
        -- Split the transport sum into the new singleton translate and the induction tail.
        rw [Finsupp.sum_add_index]
        · simp
        · simp
        · intro s a b₁ b₂
          ext t
          simp [NNReal.coe_add]
      -- Reassociate the transported continuous sum so it matches the induction hypothesis.
      simpa [transported, hsum, add_assoc]
        using htail
  have hzero :
      ((0 : (Fin q → ℝ) →₀ ℕ),
        y + x.sum (fun r n ↦ Finsupp.single (fun i ↦ r i + (σ r i : ℝ)) (n : NNReal))) ∈
          mixed_integer_relaxation_set f :=
    htransport hxy
  rw [mem_continuous_infinite_relaxation_feasible_set_iff]
  rw [mem_mixed_integer_relaxation_set_iff] at hzero
  rcases hzero with ⟨z, hz⟩
  refine (mem_integerVectors_iff).2 ?_
  refine ⟨z, ?_⟩
  simpa [continuous_infinite_balance, Function.comp_def] using hz

/-- Transporting integer mass to the continuous side rewrites the
continuous `ψ`-sum as the original `y`-sum plus the translated integer contribution. -/
lemma transportedContinuousAssignmentCutSum
    (ψ : (Fin q → ℝ) → ℝ)
    (σ : (Fin q → ℝ) → (Fin q → ℤ))
    (x : (Fin q → ℝ) →₀ ℕ)
    (y : (Fin q → ℝ) →₀ NNReal) :
    (y + x.sum (fun r n ↦ Finsupp.single (fun i ↦ r i + (σ r i : ℝ)) (n : NNReal))).sum
        (fun s a ↦ ψ s * (a : ℝ)) =
      y.sum (fun s a ↦ ψ s * (a : ℝ)) +
        x.sum (fun r n ↦ ψ (fun i ↦ r i + (σ r i : ℝ)) * (n : ℝ)) := by
  classical
  induction x using Finsupp.induction generalizing y with
  | zero =>
      -- With no transported integer mass, the rewritten cut sum is unchanged.
      simp
  | single_add r n x hr hn ih =>
      have hx_r : x r = 0 := by
        simpa [Finsupp.mem_support_iff] using hr
      have hsum :
          (Finsupp.single r n + x).sum
              (fun s m ↦ Finsupp.single (fun i ↦ s i + (σ s i : ℝ)) (m : NNReal)) =
            Finsupp.single (fun i ↦ r i + (σ r i : ℝ)) (n : NNReal) +
              x.sum (fun s m ↦ Finsupp.single (fun i ↦ s i + (σ s i : ℝ)) (m : NNReal)) := by
        -- Split the transport sum into the distinguished singleton and the tail.
        rw [Finsupp.sum_add_index]
        · simp
        · simp
        · intro s a b₁ b₂
          ext t
          simp [NNReal.coe_add]
      -- Rewrite both the transported assignment and the translated integer sum by splitting off
      -- the distinguished singleton term.
      rw [hsum, ← add_assoc, Finsupp.sum_add_index]
      · have htail :
            (x.sum (fun s m ↦ Finsupp.single (fun i ↦ s i + (σ s i : ℝ)) (m : NNReal))).sum
                (fun s a ↦ ψ s * (a : ℝ)) =
              x.sum (fun s m ↦ ψ (fun i ↦ s i + (σ s i : ℝ)) * (m : ℝ)) := by
          simpa using ih (y := 0)
        have hhead :
            (y + Finsupp.single (fun i ↦ r i + (σ r i : ℝ)) (n : NNReal)).sum
                (fun s a ↦ ψ s * (a : ℝ)) =
              y.sum (fun s a ↦ ψ s * (a : ℝ)) +
                ψ (fun i ↦ r i + (σ r i : ℝ)) * (n : ℝ) := by
          rw [Finsupp.sum_add_index]
          · simp
          · intro s
            simp
          · intro s a b₁ b₂
            simp [NNReal.coe_add, left_distrib]
        have hrhs :
            (Finsupp.single r n + x).sum
                (fun s m ↦ ψ (fun i ↦ s i + (σ s i : ℝ)) * (m : ℝ)) =
              ψ (fun i ↦ r i + (σ r i : ℝ)) * (n : ℝ) +
                x.sum (fun s m ↦ ψ (fun i ↦ s i + (σ s i : ℝ)) * (m : ℝ)) := by
          rw [Finsupp.sum_add_index]
          · simp
          · intro s
            simp
          · intro s a b₁ b₂
            simp [Nat.cast_add, left_distrib]
        rw [hhead, htail, hrhs]
        ring
      · intro s
        simp
      · intro s a b₁ b₂
        simp [NNReal.coe_add, left_distrib]

/-- The mixed-integer infinite relaxation `M_f` is nonempty. -/
theorem mixed_integer_relaxation_set_nonempty (f : Fin q → ℝ) :
    (mixed_integer_relaxation_set f).Nonempty := by
  refine ⟨(Finsupp.single (-f) 1, 0), ?_⟩
  rw [mem_mixed_integer_relaxation_set_iff]
  refine ⟨0, ?_⟩
  -- The singleton coefficient at `-f` cancels the shift `f`.
  funext i
  simp

/-- The signed balance relation associated to `M_f` allows arbitrary finitely supported
integer and real coefficients whose weighted sum with `f` lies in the embedded integer lattice. -/
@[expose] def gomory_johnson_relaxation (f : Fin q → ℝ) :
    Set (((Fin q → ℝ) →₀ ℤ) × ((Fin q → ℝ) →₀ ℝ)) :=
  { xy |
    f + xy.1.sum (fun r z ↦ (z : ℝ) • r) + xy.2.sum (fun r a ↦ a • r) ∈ ℤ^q }

/-- Membership in `gomory_johnson_relaxation` is exactly the lattice-valued balance equation in the
ambient signed bridge. -/
theorem mem_gomory_johnson_relaxation_iff
    {f : Fin q → ℝ} {x : (Fin q → ℝ) →₀ ℤ} {y : (Fin q → ℝ) →₀ ℝ} :
    (x, y) ∈ gomory_johnson_relaxation f ↔
      f + x.sum (fun r z ↦ (z : ℝ) • r) + y.sum (fun r a ↦ a • r) ∈ ℤ^q :=
  Iff.rfl

/-- Every feasible point of the mixed-integer relaxation yields a feasible point of the ambient
signed bridge. -/
theorem mem_gomory_johnson_relaxation_of_mem_mixed_integer_relaxation_set
    {f : Fin q → ℝ} {x : (Fin q → ℝ) →₀ ℕ} {y : (Fin q → ℝ) →₀ NNReal}
    (hxy : (x, y) ∈ mixed_integer_relaxation_set f) :
    (nat_assignment_to_int_assignment x, nnreal_assignment_to_real_assignment y) ∈
      gomory_johnson_relaxation f := by
  have hxsum :
      (nat_assignment_to_int_assignment x).sum (fun r z ↦ (z : ℝ) • r) =
        x.sum (fun r n ↦ (n : ℝ) • r) := by
    -- Normalize the natural assignment by summing after the canonical cast to integers.
    simpa [nat_assignment_to_int_assignment] using
      (Finsupp.sum_mapRange_index
        (f := fun n : ℕ ↦ (n : ℤ))
        (g := x)
        (h := fun r (z : ℤ) ↦ (z : ℝ) • r)
        (h0 := fun r ↦ by simp))
  have hysum :
      (nnreal_assignment_to_real_assignment y).sum (fun r a ↦ a • r) =
        y.sum (fun r a ↦ (a : ℝ) • r) := by
    -- The continuous assignment uses the same weighted sum after widening `NNReal` to `ℝ`.
    simpa [nnreal_assignment_to_real_assignment] using
      (Finsupp.sum_mapRange_index
        (g := y)
        (h := fun r a ↦ a • r)
        (h0 := fun r ↦ by simp))
  -- After both coefficient families are widened, the balance equation is unchanged.
  simpa [gomory_johnson_relaxation, mixed_integer_relaxation_set, hxsum, hysum] using hxy

/-- The ambient signed bridge is nonempty because `M_f` is nonempty. -/
theorem gomory_johnson_relaxation_nonempty (f : Fin q → ℝ) :
    (gomory_johnson_relaxation f).Nonempty := by
  rcases mixed_integer_relaxation_set_nonempty f with ⟨⟨x, y⟩, hxy⟩
  exact ⟨(nat_assignment_to_int_assignment x, nnreal_assignment_to_real_assignment y),
    mem_gomory_johnson_relaxation_of_mem_mixed_integer_relaxation_set hxy⟩

namespace pure_integer_feasible_point

/-- A feasible point of the pure-integer relaxation yields a mixed-integer feasible point by using
zero continuous part and converting its nonnegative integer coefficients to naturals. -/
theorem toMixedIntegerRelaxation
    {f : Fin q → ℝ} {x : (Fin q → ℝ) →₀ ℤ} (hx : pure_integer_feasible_point f x) :
    (int_assignment_to_nat_assignment x, 0) ∈ mixed_integer_relaxation_set f := by
  have hsum :
      (int_assignment_to_nat_assignment x).sum (fun r n ↦ (n : ℝ) • r) =
        x.sum (fun r z ↦ (z : ℝ) • r) := by
    have hsumMap :
        (nat_assignment_to_int_assignment (int_assignment_to_nat_assignment x)).sum
            (fun r z ↦ (z : ℝ) • r) =
          (int_assignment_to_nat_assignment x).sum (fun r n ↦ (n : ℝ) • r) := by
      simpa [nat_assignment_to_int_assignment] using
        (Finsupp.sum_mapRange_index
          (f := fun n : ℕ ↦ (n : ℤ))
          (hf := by simp)
          (g := int_assignment_to_nat_assignment x)
          (h := fun r (z : ℤ) ↦ (z : ℝ) • r)
          (h0 := fun r ↦ by simp))
    -- Convert the naturalized coefficients back to the original integer assignment.
    calc
      (int_assignment_to_nat_assignment x).sum (fun r n ↦ (n : ℝ) • r) =
          (nat_assignment_to_int_assignment (int_assignment_to_nat_assignment x)).sum
            (fun r z ↦ (z : ℝ) • r) := by
            exact hsumMap.symm
      _ = x.sum (fun r z ↦ (z : ℝ) • r) := by
            rw [nat_assignment_to_int_assignment_int_assignment_to_nat_assignment hx.nonneg]
  -- The mixed balance is the pure-integer balance with a zero continuous part.
  simpa [mixed_integer_relaxation_set, pure_integer_balance, hsum] using
    hx.balance_mem_integerVectors

end pure_integer_feasible_point

namespace IsContinuousInfiniteRelaxationFeasible

/-- A feasible point of the continuous relaxation yields a mixed-integer feasible point by using
zero integer part. -/
theorem toMixedIntegerRelaxation
    {f : Fin q → ℝ} {y : (Fin q → ℝ) →₀ NNReal} (hy : IsContinuousInfiniteRelaxationFeasible f y) :
    ((0 : (Fin q → ℝ) →₀ ℕ), y) ∈ mixed_integer_relaxation_set f := by
  -- This is exactly the continuous balance equation with zero integer part.
  simpa [mixed_integer_relaxation_set, continuous_infinite_balance] using
    hy.balance_mem_integerVectors

end IsContinuousInfiniteRelaxationFeasible

/-- A pair of coefficient functions `(π, ψ)` is
valid for `M_f` when `π` is pointwise nonnegative and the corresponding cut
inequality is satisfied by every feasible pair in the infinite relaxation. -/
class IsValidGomoryJohnsonPair (f : Fin q → ℝ) (π ψ : (Fin q → ℝ) → ℝ) : Prop where
  /-- The integer cut coefficient function is pointwise nonnegative. -/
  nonneg : ∀ r, 0 ≤ π r
  /-- The sum of the two cut contributions is at least one at every feasible pair. -/
  one_le {x : (Fin q → ℝ) →₀ ℕ} {y : (Fin q → ℝ) →₀ NNReal}
      (hxy : (x, y) ∈ mixed_integer_relaxation_set f) :
      1 ≤ x.sum (fun r n ↦ π r * (n : ℝ)) + y.sum (fun r a ↦ ψ r * (a : ℝ))

namespace IsValidGomoryJohnsonPair

/-- Restricting a valid mixed-integer inequality to direction `d` gives a valid
one-column inequality with scalar coefficient `π d` and continuous coefficients `ψ`. -/
theorem oneColumnCoefficientValid
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsValidGomoryJohnsonPair f π ψ) (d : Fin q → ℝ) :
    IsValidOneColumnCoefficient f ψ d (π d) := by
  intro z y hzy
  have hxy : (Finsupp.single d z, y) ∈ mixed_integer_relaxation_set f :=
    mem_one_column_mixed_relaxation_set_iff.mp hzy
  have hsum : (Finsupp.single d z).sum (fun r n ↦ π r * (n : ℝ)) = π d * (z : ℝ) :=
    Finsupp.sum_single_index (by simp)
  rw [add_comm]
  simpa only [hsum] using hπψ.one_le hxy

/-- A valid Gomory--Johnson pair satisfies the mixed-integer inequality whenever the shifted
weighted vector sum lies in the integer lattice. -/
theorem one_le_mixed_integer
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsValidGomoryJohnsonPair f π ψ)
    {x : (Fin q → ℝ) →₀ ℕ} {y : (Fin q → ℝ) →₀ NNReal}
    (hxy :
      f + x.sum (fun r n ↦ (n : ℝ) • r) + y.sum (fun r a ↦ (a : ℝ) • r) ∈ ℤ^q) :
    1 ≤ x.sum (fun r n ↦ π r * (n : ℝ)) + y.sum (fun r a ↦ ψ r * (a : ℝ)) :=
  hπψ.one_le hxy

/-- A valid Gomory--Johnson pair restricts to a valid function on the pure-integer relaxation. -/
theorem toPureIntegerValidFunction
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsValidGomoryJohnsonPair f π ψ) :
    pure_integer_valid_function f π := by
  refine
    { nonneg := ?_
      one_le_sum := ?_ }
  · -- Pointwise nonnegativity is inherited directly from the mixed valid pair.
    intro r
    exact hπψ.nonneg r
  · intro x hx
    have hx' : pure_integer_feasible_point f x := hx
    have hsum :
        (int_assignment_to_nat_assignment x).sum (fun r n ↦ π r * (n : ℝ)) =
          x.sum (fun r z ↦ π r * (z : ℝ)) := by
      have hsumMap :
          (nat_assignment_to_int_assignment (int_assignment_to_nat_assignment x)).sum
              (fun r z ↦ π r * (z : ℝ)) =
            (int_assignment_to_nat_assignment x).sum (fun r n ↦ π r * (n : ℝ)) := by
        simpa [nat_assignment_to_int_assignment] using
          (Finsupp.sum_mapRange_index
            (f := fun n : ℕ ↦ (n : ℤ))
            (hf := by simp)
            (g := int_assignment_to_nat_assignment x)
            (h := fun r (z : ℤ) ↦ π r * (z : ℝ))
            (h0 := fun r ↦ by simp))
      -- Rewrite the mixed cut sum back to the original integer coefficients.
      calc
        (int_assignment_to_nat_assignment x).sum (fun r n ↦ π r * (n : ℝ)) =
            (nat_assignment_to_int_assignment (int_assignment_to_nat_assignment x)).sum
              (fun r z ↦ π r * (z : ℝ)) := by
              exact hsumMap.symm
        _ = x.sum (fun r z ↦ π r * (z : ℝ)) := by
              rw [nat_assignment_to_int_assignment_int_assignment_to_nat_assignment hx'.nonneg]
    -- Apply mixed validity to the transported feasible point and simplify the zero continuous part.
    simpa [hsum, mul_comm] using
      hπψ.one_le (pure_integer_feasible_point.toMixedIntegerRelaxation hx')

/-- A valid Gomory--Johnson pair restricts to a valid function on the continuous relaxation. -/
theorem toContinuousValidFunction
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsValidGomoryJohnsonPair f π ψ) :
    IsValidFunctionForContinuousInfiniteRelaxation f ψ := by
  refine { one_le := ?_ }
  intro y hy
  -- Apply mixed validity to the continuous feasible point with zero integer part.
  simpa using hπψ.one_le (IsContinuousInfiniteRelaxationFeasible.toMixedIntegerRelaxation hy)

/-- A lifting restricts to the validity inequality for the continuous relaxation `R_f` by taking
the integer assignment to be zero. -/
theorem continuous_valid
    {f : Fin q → ℝ}
    {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsValidGomoryJohnsonPair f π ψ)
    {y : (Fin q → ℝ) →₀ NNReal}
    (hy : f + y.sum (fun r a ↦ (a : ℝ) • r) ∈ ℤ^q) :
    1 ≤ y.sum (fun r a ↦ ψ r * (a : ℝ)) :=
  (toContinuousValidFunction hπψ).one_le ⟨hy⟩

end IsValidGomoryJohnsonPair

/-- A valid pair `(π, ψ)` is minimal when every valid pair lying
pointwise below it coincides with `(π, ψ)`. -/
class IsMinimalValidGomoryJohnsonPair (f : Fin q → ℝ) (π ψ : (Fin q → ℝ) → ℝ) :
    Prop extends IsValidGomoryJohnsonPair f π ψ where
  /-- A valid pair for the same shift lying pointwise below both coefficients coincides with
  the minimal pair in both coefficient functions. -/
  eq_of_le {π' ψ' : (Fin q → ℝ) → ℝ}
      (hπ'ψ' : IsValidGomoryJohnsonPair f π' ψ')
      (hπle : ∀ r, π' r ≤ π r)
      (hψle : ∀ r, ψ' r ≤ ψ r) :
      π' = π ∧ ψ' = ψ

attribute [-instance] IsMinimalValidGomoryJohnsonPair.toIsValidGomoryJohnsonPair

/-- A minimal valid Gomory–Johnson pair is valid for the same shift. -/
instance instIsValidGomoryJohnsonPair
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ} [hπψ : IsMinimalValidGomoryJohnsonPair f π ψ] :
    IsValidGomoryJohnsonPair f π ψ :=
  hπψ.toIsValidGomoryJohnsonPair

/-- For a rational shift `f` and rational direction `r`, one copy of `-f` and
`M * rational_vector_common_denominator r` copies of `r` give a feasible mixed-integer
assignment with zero continuous part. -/
private lemma rationalSliceTestPoint_memMixedIntegerRelaxationSet
    (f r : Fin q → ℚ) (M : ℕ) :
    ( Finsupp.single (fun i ↦ -(f i : ℝ)) 1 +
        Finsupp.single (fun i ↦ (r i : ℝ))
          (M * rational_vector_common_denominator r),
      (0 : (Fin q → ℝ) →₀ NNReal)) ∈ mixed_integer_relaxation_set (fun i ↦ (f i : ℝ)) := by
  rw [mem_mixed_integer_relaxation_set_iff]
  refine ⟨fun i ↦ (M : ℤ) * common_denominator_scaled_vector r i, ?_⟩
  have hbase :
      (Finsupp.single (fun i ↦ -(f i : ℝ)) 1).sum (fun s n ↦ (n : ℝ) • s) =
        (fun i ↦ -(f i : ℝ)) := by
    -- The base singleton contributes exactly one copy of `-f`.
    rw [Finsupp.sum_single_index]
    · ext i
      simp
    · simp
  have hdir :
      (Finsupp.single (fun i ↦ (r i : ℝ))
          (M * rational_vector_common_denominator r)).sum
        (fun s n ↦ (n : ℝ) • s) =
        (((M * rational_vector_common_denominator r : ℕ) : ℝ)) •
          (fun i ↦ (r i : ℝ)) := by
    -- The directional singleton contributes the expected scalar multiple of `r`.
    rw [Finsupp.sum_single_index]
    ext i
    simp [Pi.smul_apply, smul_eq_mul]
  have hscaled :
      (((M * rational_vector_common_denominator r : ℕ) : ℝ)) •
          (fun i ↦ (r i : ℝ)) =
        fun i ↦ (((M : ℤ) * common_denominator_scaled_vector r i : ℤ) : ℝ) := by
    -- Convert the denominator-cleared rational direction into the integer witness on `ℤ^q`.
    ext i
    have hi :
        ((common_denominator_scaled_vector r i : ℤ) : ℝ) =
          (rational_vector_common_denominator r : ℝ) * (r i : ℝ) := by
      simpa [Pi.smul_apply, smul_eq_mul] using
        congrFun (common_denominator_scaled_vector_eq_smul_real r) i
    calc
      ((((M * rational_vector_common_denominator r : ℕ) : ℝ)) • (fun i ↦ (r i : ℝ))) i =
          (((M * rational_vector_common_denominator r : ℕ) : ℝ)) * (r i : ℝ) := by
            simp [Pi.smul_apply, smul_eq_mul]
      _ = (M : ℝ) * ((rational_vector_common_denominator r : ℝ) * (r i : ℝ)) := by
            simp [Nat.cast_mul, mul_assoc]
      _ = (M : ℝ) * ((common_denominator_scaled_vector r i : ℤ) : ℝ) := by
            rw [hi.symm]
      _ = (((M : ℤ) * common_denominator_scaled_vector r i : ℤ) : ℝ) := by
            simp
  have hxsum :
      (Finsupp.single (fun i ↦ -(f i : ℝ)) 1 +
          Finsupp.single (fun i ↦ (r i : ℝ))
            (M * rational_vector_common_denominator r)).sum
        (fun s n ↦ (n : ℝ) • s) =
        (fun i ↦ -(f i : ℝ)) +
          fun i ↦ (((M : ℤ) * common_denominator_scaled_vector r i : ℤ) : ℝ) := by
    calc
      (Finsupp.single (fun i ↦ -(f i : ℝ)) 1 +
            Finsupp.single (fun i ↦ (r i : ℝ))
              (M * rational_vector_common_denominator r)).sum
          (fun s n ↦ (n : ℝ) • s) =
          (Finsupp.single (fun i ↦ -(f i : ℝ)) 1).sum (fun s n ↦ (n : ℝ) • s) +
            (Finsupp.single (fun i ↦ (r i : ℝ))
              (M * rational_vector_common_denominator r)).sum
              (fun s n ↦ (n : ℝ) • s) := by
            rw [Finsupp.sum_add_index]
            · simp
            · simp
            · intro s hs b₁ b₂
              ext i
              simp [Nat.cast_add, add_mul]
      _ = (fun i ↦ -(f i : ℝ)) +
            ((((M * rational_vector_common_denominator r : ℕ) : ℝ)) •
              (fun i ↦ (r i : ℝ))) := by
            rw [hbase, hdir]
      _ = (fun i ↦ -(f i : ℝ)) +
            fun i ↦ (((M : ℤ) * common_denominator_scaled_vector r i : ℤ) : ℝ) := by
            rw [hscaled]
  -- The `-f` singleton cancels the shift, leaving the denominator-cleared multiple of `r`.
  rw [hxsum]
  ext i
  simp

/-- The integer cut value of one copy of `-f` and
`M * rational_vector_common_denominator r` copies of `r` is the contribution at
`-f` plus the coefficient at `r` times its multiplicity. -/
private lemma rationalSliceTestPoint_cutValue
    (f : Fin q → ℚ) (π : (Fin q → ℝ) → ℝ) (r : Fin q → ℚ) (M : ℕ) :
    (Finsupp.single (fun i ↦ -(f i : ℝ)) 1 +
        Finsupp.single (fun i ↦ (r i : ℝ))
          (M * rational_vector_common_denominator r)).sum
      (fun s n ↦ π s * (n : ℝ)) =
      π (fun i ↦ -(f i : ℝ)) +
        π (fun i ↦ (r i : ℝ)) *
          (((M * rational_vector_common_denominator r : ℕ) : ℝ)) := by
  have hbase :
      (Finsupp.single (fun i ↦ -(f i : ℝ)) 1).sum
        (fun s n ↦ π s * (n : ℝ)) =
        π (fun i ↦ -(f i : ℝ)) := by
    -- The base singleton contributes a single copy of `π (-f)`.
    rw [Finsupp.sum_single_index]
    · simp
    · simp
  have hdir :
      (Finsupp.single (fun i ↦ (r i : ℝ))
          (M * rational_vector_common_denominator r)).sum
        (fun s n ↦ π s * (n : ℝ)) =
        π (fun i ↦ (r i : ℝ)) *
          (((M * rational_vector_common_denominator r : ℕ) : ℝ)) := by
    -- The directional singleton contributes the slope `π r` times the chosen step size.
    rw [Finsupp.sum_single_index]
    simp
  have hsum :
      (Finsupp.single (fun i ↦ -(f i : ℝ)) 1 +
          Finsupp.single (fun i ↦ (r i : ℝ))
            (M * rational_vector_common_denominator r)).sum
        (fun s n ↦ π s * (n : ℝ)) =
        π (fun i ↦ -(f i : ℝ)) +
          π (fun i ↦ (r i : ℝ)) *
            (((M * rational_vector_common_denominator r : ℕ) : ℝ)) := by
    calc
      (Finsupp.single (fun i ↦ -(f i : ℝ)) 1 +
            Finsupp.single (fun i ↦ (r i : ℝ))
              (M * rational_vector_common_denominator r)).sum
          (fun s n ↦ π s * (n : ℝ)) =
          (Finsupp.single (fun i ↦ -(f i : ℝ)) 1).sum
              (fun s n ↦ π s * (n : ℝ)) +
            (Finsupp.single (fun i ↦ (r i : ℝ))
              (M * rational_vector_common_denominator r)).sum
              (fun s n ↦ π s * (n : ℝ)) := by
            rw [Finsupp.sum_add_index]
            · simp
            · simp
            · intro s hs a b
              simp [Nat.cast_add, left_distrib]
      _ = π (fun i ↦ -(f i : ℝ)) +
            π (fun i ↦ (r i : ℝ)) *
              (((M * rational_vector_common_denominator r : ℕ) : ℝ)) := by
            rw [hbase, hdir]
  -- Linearize the finitely supported sum so the two singleton contributions appear separately.
  exact hsum

/-- For a rational shift `f`, if the cut defined by `π` and `ψ` has value at least `1`
on every feasible mixed-integer assignment, then its integer coefficient `π` is
nonnegative on every rational direction. -/
theorem mixed_integer_cut_nonneg_on_rational_vectors
    (f : Fin q → ℚ)
    (π ψ : (Fin q → ℝ) → ℝ)
    (hvalid :
      ∀ {x : (Fin q → ℝ) →₀ ℕ} {y : (Fin q → ℝ) →₀ NNReal},
        (x, y) ∈ mixed_integer_relaxation_set (fun i ↦ (f i : ℝ)) →
          1 ≤ x.sum (fun r n ↦ π r * (n : ℝ)) + y.sum (fun r a ↦ ψ r * (a : ℝ)))
    (r : Fin q → ℚ) :
    0 ≤ π (fun i ↦ (r i : ℝ)) := by
  -- Route correction: contradict validity by sending a feasible rational-slice test point
  -- far enough in a direction where `π` is assumed negative.
  by_contra hnonneg
  have hneg : π (fun i ↦ (r i : ℝ)) < 0 := by
    exact lt_of_not_ge hnonneg
  have hDpos : 0 < rational_vector_common_denominator r := by
    exact Nat.pos_of_ne_zero (rational_vector_common_denominator_ne_zero r)
  -- Choose enough denominator-cleared copies of `r` to force the cut value below `1`.
  obtain ⟨M, hM⟩ :=
    exists_nat_cutViolation_of_negativeSlope
      (a := π (fun i ↦ -(f i : ℝ)))
      (b := π (fun i ↦ (r i : ℝ)))
      (D := rational_vector_common_denominator r)
      hneg hDpos
  have hvalidM :
      1 ≤
        (Finsupp.single (fun i ↦ -(f i : ℝ)) 1 +
            Finsupp.single (fun i ↦ (r i : ℝ))
              (M * rational_vector_common_denominator r)).sum
            (fun s n ↦ π s * (n : ℝ)) +
          (0 : (Fin q → ℝ) →₀ NNReal).sum (fun s a ↦ ψ s * (a : ℝ)) := by
    exact hvalid
      (rationalSliceTestPoint_memMixedIntegerRelaxationSet (f := f) (r := r) (M := M))
  -- Normalize the cut expression at the chosen feasible test point.
  rw [rationalSliceTestPoint_cutValue (f := f) (π := π) (r := r) (M := M)] at hvalidM
  have hvalidM' :
      1 ≤
        π (fun i ↦ -(f i : ℝ)) +
          π (fun i ↦ (r i : ℝ)) *
            (((M * rational_vector_common_denominator r : ℕ) : ℝ)) := by
    simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using hvalidM
  nlinarith

/-- For a valid Gomory–Johnson pair at a rational shift, the integer coefficient is
nonnegative at every rational direction. -/
theorem IsValidGomoryJohnsonPair.nonneg_on_rational_vectors
    {f : Fin q → ℚ}
    {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsValidGomoryJohnsonPair (fun i ↦ (f i : ℝ)) π ψ)
    (r : Fin q → ℚ) :
    0 ≤ π (fun i ↦ (r i : ℝ)) :=
  hπψ.nonneg (fun i ↦ (r i : ℝ))
