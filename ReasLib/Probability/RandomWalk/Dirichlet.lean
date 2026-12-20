/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Dirichlet energy and effective conductance

The Dirichlet energy of a potential is half the sum over ordered vertex pairs of
the conductance times the squared potential difference. Effective conductance is
the infimum of this energy among finite-energy potentials that are zero on one
boundary set and one on the other.

On finite networks all potentials have finite energy. Reindexing the vertices or
adjoining isolated vertices preserves the effective conductance between the
corresponding boundary sets.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open scoped BigOperators ENNReal

noncomputable section

universe u

namespace ProbabilityTheory.Dirichlet

/-- The Dirichlet energy of a potential is half the real sum over ordered vertex pairs of the
conductance converted to a real number times the squared potential difference. -/
@[expose] def energy {E : Type u} (C : E → E → ℝ≥0∞) (u : E → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∑' e : E × E, (C e.1 e.2).toReal * (u e.1 - u e.2) ^ (2 : ℕ)

/-- On a finite vertex type, Dirichlet energy is half the ordered double sum of the
conductances converted to real numbers times the squared potential differences. -/
theorem energy_eq_sum {E : Type u} [Fintype E] (C : E → E → ℝ≥0∞) (u : E → ℝ) :
    energy C u =
      (1 / 2 : ℝ) * ∑ x : E, ∑ y : E, (C x y).toReal * (u x - u y) ^ (2 : ℕ) := by
  rw [energy, tsum_fintype, Fintype.sum_prod_type]

/-- A potential has finite Dirichlet energy when its weighted squared differences are summable
over all ordered vertex pairs. -/
@[expose] def HasFiniteEnergy {E : Type u} (C : E → E → ℝ≥0∞) (u : E → ℝ) : Prop :=
  Summable (fun e : E × E ↦ (C e.1 e.2).toReal * (u e.1 - u e.2) ^ (2 : ℕ))

/-- Finite Dirichlet energy is equivalent to summability of the ordered-pair energy series. -/
theorem hasFiniteEnergy_iff {E : Type u} (C : E → E → ℝ≥0∞) (u : E → ℝ) :
    HasFiniteEnergy C u ↔
      Summable (fun e : E × E ↦ (C e.1 e.2).toReal * (u e.1 - u e.2) ^ (2 : ℕ)) := by
  rfl

/-- The effective conductance between two boundary sets is the infimum of the Dirichlet energies
of finite-energy potentials equal to zero on `A0` and one on `A1`. -/
@[expose] def effectiveConductance {E : Type u}
    (C : E → E → ℝ≥0∞) (A0 A1 : Set E) : ℝ :=
  sInf <|
    energy C ''
      {u : E → ℝ |
        HasFiniteEnergy C u ∧
          Set.EqOn u (fun _ : E ↦ 0) A0 ∧ Set.EqOn u (fun _ : E ↦ 1) A1}

/-- Effective conductance is the real infimum of the energy values attained by finite-energy
potentials that are zero on `A0` and one on `A1`. -/
theorem effectiveConductance_def {E : Type u}
    (C : E → E → ℝ≥0∞) (A0 A1 : Set E) :
    effectiveConductance C A0 A1 =
      (sInf <|
        energy C ''
          {u : E → ℝ |
            HasFiniteEnergy C u ∧
              Set.EqOn u (fun _ : E ↦ 0) A0 ∧ Set.EqOn u (fun _ : E ↦ 1) A1}) := rfl

/-- On a finite network, effective conductance is the infimum of the energies of all potentials
equal to zero on the first boundary set and one on the second. -/
theorem effectiveConductance_eq_sInf_energy {E : Type u} [Fintype E]
    (C : E → E → ℝ≥0∞) (A0 A1 : Set E) :
    effectiveConductance C A0 A1 =
      sInf (energy C ''
        {u : E → ℝ | Set.EqOn u (fun _ : E ↦ 0) A0 ∧ Set.EqOn u (fun _ : E ↦ 1) A1}) := by
  rw [effectiveConductance_def]
  have hfinite (u : E → ℝ) : HasFiniteEnergy C u :=
    (hasFiniteEnergy_iff C u).2 Summable.of_finite
  simp only [hfinite, true_and]

/-- Reindexing a finite network along an equivalence preserves the
Dirichlet energy of a transported potential. -/
theorem energy_comp_equiv
    {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (D : β → β → ℝ≥0∞) (u : β → ℝ) :
    energy (fun a b ↦ D (e a) (e b)) (fun a ↦ u (e a)) =
      energy D u := by
  -- Proof comment: reindex both finite sums along `e`; the pulled-back potential has the same
  -- edge differences after the carrier relabeling.
  simp only [energy_eq_sum]
  calc
    (1 / 2 : ℝ) *
        ∑ a : α, ∑ b : α, (D (e a) (e b)).toReal * (u (e a) - u (e b)) ^ (2 : ℕ)
        =
      (1 / 2 : ℝ) *
        ∑ a : α, ∑ b : β, (D (e a) b).toReal * (u (e a) - u b) ^ (2 : ℕ) := by
          congr 1
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simpa using
            Equiv.sum_comp e
              (fun b : β ↦ (D (e a) b).toReal * (u (e a) - u b) ^ (2 : ℕ))
    _ =
      (1 / 2 : ℝ) *
        ∑ a : β, ∑ b : β, (D a b).toReal * (u a - u b) ^ (2 : ℕ) := by
          congr 1
          simpa using
            Equiv.sum_comp e
              (fun a : β ↦ ∑ b : β, (D a b).toReal * (u a - u b) ^ (2 : ℕ))

/-- Finite effective conductance is invariant under reindexing the
carrier by an equivalence, provided the boundary sets are transported by the same equivalence. -/
theorem effectiveConductance_comp_equiv
    {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (D : β → β → ℝ≥0∞) (A0 A1 : Set α) :
    effectiveConductance (fun a b ↦ D (e a) (e b)) A0 A1 =
      effectiveConductance D (e '' A0) (e '' A1) := by
  let Dpull : α → α → ℝ≥0∞ := fun a b ↦ D (e a) (e b)
  let Sα : Set ℝ :=
    energy Dpull ''
      {v : α → ℝ | Set.EqOn v (fun _ : α ↦ 0) A0 ∧ Set.EqOn v (fun _ : α ↦ 1) A1}
  let Sβ : Set ℝ :=
    energy D ''
      {v : β → ℝ | Set.EqOn v (fun _ : β ↦ 0) (e '' A0) ∧ Set.EqOn v (fun _ : β ↦ 1) (e '' A1)}
  have hSets : Sα = Sβ := by
    -- Proof comment: transporting admissible potentials across `e` preserves both the boundary
    -- conditions and the Dirichlet energy, so the two infimum sets coincide.
    ext r
    constructor
    · rintro ⟨v, ⟨hv0, hv1⟩, rfl⟩
      refine ⟨fun b ↦ v (e.symm b), ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · intro b hb
          rcases hb with ⟨a, ha, rfl⟩
          simpa using hv0 ha
        · intro b hb
          rcases hb with ⟨a, ha, rfl⟩
          simpa using hv1 ha
      · symm
        simpa [Dpull] using
          (energy_comp_equiv
            (e := e) (D := D) (u := fun b ↦ v (e.symm b)))
    · rintro ⟨v, ⟨hv0, hv1⟩, rfl⟩
      refine ⟨fun a ↦ v (e a), ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · intro a ha
          exact hv0 ⟨a, ha, rfl⟩
        · intro a ha
          exact hv1 ⟨a, ha, rfl⟩
      · simpa [Dpull] using
          (energy_comp_equiv (e := e) (D := D) (u := v))
  -- Proof comment: once the admissible energy sets agree literally, the defining infima agree.
  simp only [effectiveConductance_eq_sInf_energy]
  simpa [Dpull, Sα, Sβ] using congrArg sInf hSets

/-- Adjoining an isolated right summand does not change the Dirichlet
energy because only the left-left conductances contribute. -/
theorem energy_sumRightZero
    {α β : Type*} [Fintype α] [Fintype β]
    (D : α → α → ℝ≥0∞) (u : α ⊕ β → ℝ) :
    energy
        (Sum.elim (fun a ↦ Sum.elim (D a) (fun _ : β ↦ 0)) (fun _ : β ↦ fun _ ↦ 0)) u =
      energy D (fun a ↦ u (Sum.inl a)) := by
  -- Proof comment: every edge meeting the right summand has conductance `0`, so the finite
  -- double sum collapses to the left-left block.
  simp only [energy_eq_sum]
  rw [Fintype.sum_sum_type]
  simp [Fintype.sum_sum_type]

/-- Adding isolated vertices on the right does not change effective
conductance when both boundary sets live on the original left carrier. -/
theorem effectiveConductance_sumRightZero_eq
    {α β : Type*} [Fintype α] [Fintype β]
    (D : α → α → ℝ≥0∞) (A0 A1 : Set α) :
    effectiveConductance
        (Sum.elim (fun a ↦ Sum.elim (D a) (fun _ : β ↦ 0)) (fun _ : β ↦ fun _ ↦ 0))
        (Sum.inl '' A0) (Sum.inl '' A1) =
      effectiveConductance D A0 A1 := by
  let Dsum : (α ⊕ β) → (α ⊕ β) → ℝ≥0∞ :=
    Sum.elim (fun a ↦ Sum.elim (D a) (fun _ : β ↦ 0)) (fun _ : β ↦ fun _ ↦ 0)
  let Ssum : Set ℝ :=
    energy Dsum ''
      {u : (α ⊕ β) → ℝ |
        Set.EqOn u (fun _ : α ⊕ β ↦ 0) (Sum.inl '' A0) ∧
          Set.EqOn u (fun _ : α ⊕ β ↦ 1) (Sum.inl '' A1)}
  let S : Set ℝ :=
    energy D ''
      {u : α → ℝ | Set.EqOn u (fun _ : α ↦ 0) A0 ∧ Set.EqOn u (fun _ : α ↦ 1) A1}
  have hSets : Ssum = S := by
    -- Proof comment: restriction to the left carrier and extension by `0` on the isolated right
    -- carrier preserve both boundary conditions and Dirichlet energy.
    ext r
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      refine ⟨fun a ↦ u (Sum.inl a), ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · intro a ha
          exact hu0 ⟨a, ha, rfl⟩
        · intro a ha
          exact hu1 ⟨a, ha, rfl⟩
      · simpa [Ssum, S, Dsum] using (energy_sumRightZero D u).symm
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      refine ⟨Sum.elim u (fun _ : β ↦ 0), ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · intro z hz
          rcases hz with ⟨a, ha, rfl⟩
          simpa using hu0 ha
        · intro z hz
          rcases hz with ⟨a, ha, rfl⟩
          simpa using hu1 ha
      · simpa [Ssum, S, Dsum] using
          (energy_sumRightZero D (Sum.elim u (fun _ : β ↦ 0)))
  -- Proof comment: once the admissible energy sets agree, their defining infima agree as well.
  simp only [effectiveConductance_eq_sInf_energy]
  simpa [Dsum, Ssum, S] using congrArg sInf hSets

end ProbabilityTheory.Dirichlet
