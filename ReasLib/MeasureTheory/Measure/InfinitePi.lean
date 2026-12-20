/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.ProductMeasure
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Countable product probability measures

The product of a sequence of probability measures on dependent
measurable spaces is uniquely determined by its masses on measurable
initial cylinders. Each such mass is the product of the finitely many
constrained coordinate masses.

For sequences in a common space, the measurable equivalence separating
coordinate zero from the shifted tail sends the infinite product law
to the product of the zeroth marginal and the shifted infinite product.
-/

public section

namespace MeasureTheory.Measure

open scoped BigOperators

universe u

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]

variable (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]

/-- A measure on a dependent countable product equals the infinite product of the
factor probabilities if its mass on every measurable initial cylinder is the product
of the corresponding factor masses. -/
private theorem eq_infinitePi_of_apply_initialCylinders
    {P : Measure (∀ n, Ω n)}
    (hP :
      ∀ n (A : ∀ i, Set (Ω i)),
        (∀ i ∈ Finset.range (n + 1), MeasurableSet (A i)) →
          P (Set.pi (Finset.range (n + 1)) A) =
            ∏ i ∈ Finset.range (n + 1), μ i (A i)) :
    P = Measure.infinitePi μ := by
  apply Measure.eq_infinitePi μ
  intro s t ht
  let n := s.sup id
  let A : ∀ i, Set (Ω i) := fun i ↦ if i ∈ s then t i else Set.univ
  have hA :
      ∀ i ∈ Finset.range (n + 1), MeasurableSet (A i) := by
    intro i hi
    by_cases his : i ∈ s
    · simpa [A, his] using ht i
    · simp [A, his]
  have hs_range : s ⊆ Finset.range (n + 1) := by
    simpa [n] using Finset.subset_range_sup_succ s
  have hs : Set.pi s t = Set.pi (Finset.range (n + 1)) A := by
    ext x
    rw [Set.mem_pi, Set.mem_pi]
    constructor
    · intro hx i hi
      by_cases his : i ∈ s
      · simpa [A, his] using hx i his
      · simp [A, his]
    · intro hx i hi
      have hir : i ∈ Finset.range (n + 1) := hs_range hi
      have his : i ∈ s := hi
      simpa only [A, ite_eq_left his] using hx i hir
  have hprod :
      ∏ i ∈ Finset.range (n + 1), μ i (A i) = ∏ i ∈ s, μ i (t i) := by
    calc
      ∏ i ∈ Finset.range (n + 1), μ i (A i) = ∏ i ∈ s, μ i (A i) := by
        symm
        exact Finset.prod_subset hs_range (by
          intro i hi hir
          simp [A, hir])
      _ = ∏ i ∈ s, μ i (t i) := by
        refine Finset.prod_congr rfl ?_
        intro i hi
        simp [A, hi]
  rw [hs, hP n A hA, hprod]

-- Proof sketch: use the canonical infinite product measure `Measure.infinitePi μ` for existence,
-- obtain the initial-cylinder formula by specializing the product-measure rectangle formula to
-- `Finset.range (n + 1)`, and prove uniqueness by reducing initial cylinders to the determining
-- π-system from the infinite-product construction.
/-- A sequence of probability measures on dependent measurable spaces admits a unique
measure on the countable product whose mass on each measurable initial cylinder is the
product of the corresponding factor masses. This measure is a probability measure. -/
theorem existsUnique_apply_initialCylinders :
    ∃! P : Measure (∀ n, Ω n),
      ∀ n (A : ∀ i, Set (Ω i)),
        (∀ i ∈ Finset.range (n + 1), MeasurableSet (A i)) →
          P (Set.pi (Finset.range (n + 1)) A) =
            ∏ i ∈ Finset.range (n + 1), μ i (A i) := by
  refine ⟨Measure.infinitePi μ, ?_, ?_⟩
  · intro n A hA
    simpa using Measure.infinitePi_pi μ hA
  · intro P hP
    exact eq_infinitePi_of_apply_initialCylinders μ hP

end MeasureTheory.Measure

open MeasureTheory
open scoped BigOperators

namespace MeasurableEquiv

/-- Split a sequence into its head entry and the shifted tail row, and
glue such a pair back into a full row. -/
@[expose] noncomputable def natHeadTail {α : Type*} [MeasurableSpace α] : (α × (ℕ → α)) ≃ᵐ (ℕ → α) where
  toFun p
    | 0 => p.1
    | n + 1 => p.2 n
  invFun x := (x 0, fun n : ℕ ↦ x (n + 1))
  left_inv := by
    intro p
    ext <;> rfl
  right_inv := by
    intro x
    funext n
    cases n <;> rfl
  measurable_toFun := by
    -- Proof comment: every output coordinate is either the head projection or one shifted tail
    -- coordinate.
    refine Measurable.of_eval fun n ↦ ?_
    cases n with
    | zero =>
        simpa using measurable_fst
    | succ n =>
        exact (measurable_pi_apply n).comp measurable_snd
  measurable_invFun := by
    -- Proof comment: the inverse packages the `0`th coordinate together with the shifted tail
    -- coordinate projections.
    refine (measurable_pi_apply 0).prodMk ?_
    refine Measurable.of_eval fun n ↦ ?_
    simpa using (measurable_pi_apply (n + 1 : ℕ))

/-- Finite-coordinate boxes on the row space pull back through
`MeasurableEquiv.natHeadTail` to the corresponding head constraint and shifted tail box. -/
lemma natHeadTail_preimage_pi
    {α : Type*} [MeasurableSpace α] (s : Finset ℕ) (t : ℕ → Set α) :
    MeasurableEquiv.natHeadTail ⁻¹' Set.pi s t =
      ((if 0 ∈ s then t 0 else _root_.Set.univ) ×ˢ
        Set.pi (s.preimage Nat.succ Nat.succ_injective.injOn)
          (fun n : ℕ ↦ t (n + 1))) := by
  -- Proof comment: the head entry controls exactly coordinate `0`, while every positive row
  -- coordinate corresponds to one tail coordinate shifted by `1`.
  ext p
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi]
  constructor
  · intro hp
    refine ⟨?_, ?_⟩
    · by_cases h0 : 0 ∈ s
      · simpa [MeasurableEquiv.natHeadTail, h0] using hp 0 h0
      · simp [h0]
    · intro n hn
      have hsucc : n + 1 ∈ s := by
        simpa using hn
      simpa [MeasurableEquiv.natHeadTail] using hp (n + 1) hsucc
  · rintro ⟨hhead, htail⟩ n hn
    cases n with
    | zero =>
        have h0 : 0 ∈ s := hn
        simpa [MeasurableEquiv.natHeadTail, h0] using hhead
    | succ n =>
        have htailMem : n ∈ s.preimage Nat.succ Nat.succ_injective.injOn := by
          simpa using hn
        simpa [MeasurableEquiv.natHeadTail] using htail n htailMem

end MeasurableEquiv

namespace MeasureTheory.Measure

/-- Shifting a finite product over the successor-preimage of a finite
set matches the product over the positive coordinates of the original set. -/
private lemma prod_preimage_succ_eq_prod_erase_zero
    {α : Type*} [CommMonoid α] (s : Finset ℕ) (F : ℕ → α) :
    ∏ n ∈ s.preimage Nat.succ Nat.succ_injective.injOn, F (n + 1) =
      ∏ n ∈ s.erase 0, F n := by
  classical
  -- Proof comment: `n ↦ n + 1` bijects the successor-preimage of `s` with the positive elements
  -- of `s`.
  refine Finset.prod_bij (fun n _ ↦ n + 1) ?_ ?_ ?_ ?_
  · intro n hn
    refine Finset.mem_erase.2 ⟨Nat.succ_ne_zero n, ?_⟩
    simpa using hn
  · intro a₁ _ a₂ _ hEq
    exact Nat.succ_injective hEq
  · intro b hb
    rcases Nat.exists_eq_succ_of_ne_zero (Finset.mem_erase.1 hb).1 with ⟨a, rfl⟩
    refine ⟨a, ?_, rfl⟩
    simpa using (Finset.mem_erase.1 hb).2
  · intro n hn
    rfl

/-- The infinite product of probability measures splits under the inverse of
`MeasurableEquiv.natHeadTail` into the coordinate-zero marginal and the shifted product. -/
lemma infinitePi_map_natHeadTail
    {α : Type*} [MeasurableSpace α] (μ : ℕ → Measure α)
    [∀ n, IsProbabilityMeasure (μ n)] :
    Measure.map MeasurableEquiv.natHeadTail.symm (Measure.infinitePi μ) =
      (μ 0).prod (Measure.infinitePi fun n : ℕ ↦ μ (n + 1)) := by
  classical
  let νTail : Measure (ℕ → α) := Measure.infinitePi fun n : ℕ ↦ μ (n + 1)
  have hreverse :
      Measure.map MeasurableEquiv.natHeadTail ((μ 0).prod νTail) =
        Measure.infinitePi μ := by
    -- Proof comment: match the reverse pushforward with the canonical row product law on finite
    -- cylinders, where the available head/tail preimage lemma has the correct orientation.
    apply Measure.eq_infinitePi (μ := μ)
    intro s t ht
    let tailIndices := s.preimage Nat.succ Nat.succ_injective.injOn
    have hpiMeas : MeasurableSet (Set.pi s t) := by
      exact MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
    have htailPi :
        νTail
            (Set.pi tailIndices
              (fun n : ℕ ↦ t (n + 1))) =
          ∏ n ∈ tailIndices,
            μ (n + 1) (t (n + 1)) := by
      exact Measure.infinitePi_pi
        (μ := fun n : ℕ ↦ μ (n + 1))
        (s := tailIndices)
        (t := fun n : ℕ ↦ t (n + 1))
        (fun n _ ↦ ht (n + 1))
    have htailShift :
        ∏ n ∈ tailIndices,
            μ (n + 1) (t (n + 1)) =
          ∏ n ∈ s.erase 0, μ n (t n) := by
      simpa using
        (prod_preimage_succ_eq_prod_erase_zero
          (s := s) (F := fun n : ℕ ↦ μ n (t n)))
    calc
      (Measure.map MeasurableEquiv.natHeadTail ((μ 0).prod νTail)) (Set.pi s t)
          = ((μ 0).prod νTail) (MeasurableEquiv.natHeadTail ⁻¹' Set.pi s t) := by
              simpa using
                (Measure.map_apply (μ := (μ 0).prod νTail)
                  MeasurableEquiv.natHeadTail.measurable hpiMeas)
      _ = ((μ 0).prod νTail)
            (((if 0 ∈ s then t 0 else Set.univ) ×ˢ
              Set.pi tailIndices
                (fun n : ℕ ↦ t (n + 1)))) := by
            rw [MeasurableEquiv.natHeadTail_preimage_pi]
      _ = (μ 0) (if 0 ∈ s then t 0 else Set.univ) *
            νTail
              (Set.pi tailIndices
                (fun n : ℕ ↦ t (n + 1))) := by
            rw [Measure.prod_prod]
      _ = (μ 0) (if 0 ∈ s then t 0 else Set.univ) *
            ∏ n ∈ s.erase 0, μ n (t n) := by
            rw [htailPi, htailShift]
      _ = ∏ n ∈ s, μ n (t n) := by
            by_cases h0 : 0 ∈ s
            · rw [ite_eq_left h0]
              simpa using
                (Finset.mul_prod_erase (s := s) (f := fun n : ℕ ↦ μ n (t n))
                  (h := h0))
            · rw [ite_eq_right h0]
              simp [Finset.erase_eq_self.mpr h0]
  -- Proof comment: once the reverse pushforward is identified, map back through the inverse
  -- measurable equivalence to recover the original head/tail pushforward statement.
  have hmapBack :
      Measure.map MeasurableEquiv.natHeadTail.symm
          (Measure.map MeasurableEquiv.natHeadTail ((μ 0).prod νTail)) =
        Measure.map MeasurableEquiv.natHeadTail.symm
          (Measure.infinitePi μ) := by
    exact congrArg (Measure.map MeasurableEquiv.natHeadTail.symm) hreverse
  rw [MeasurableEquiv.map_symm_map] at hmapBack
  exact hmapBack.symm

end MeasureTheory.Measure
