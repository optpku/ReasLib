/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.SetAlgebra
public import ReasLib.MeasureTheory.MeasurableSpace.Generate
public import Mathlib.Data.Set.Finite.Lattice

/-!
# The finite–cofinite algebra

The finite and cofinite subsets of a nonempty type form a set algebra.
On an infinite type, one can choose a countably infinite set whose complement
is infinite. The set lies in the generated σ-algebra as a countable union
of singletons and shows that the original algebra is strictly smaller.
-/

@[expose] public section

open Set MeasureTheory MeasurableSpace
open scoped MeasureTheory

universe u

/-- The family of finite or cofinite subsets of `Ω`. -/
def MeasureTheory.finiteOrCofiniteFamily (Ω : Type u) : Set (Set Ω) :=
  {s : Set Ω | s.Finite ∨ sᶜ.Finite}

/-- On a nonempty space, the finite-or-cofinite
subsets form an algebra of sets. -/
theorem MeasureTheory.finiteOrCofiniteFamily_isSetAlgebra (Ω : Type u) [Nonempty Ω] :
    IsSetAlgebra (MeasureTheory.finiteOrCofiniteFamily Ω) := by
  refine
    { empty_mem := by
        simp [MeasureTheory.finiteOrCofiniteFamily]
      compl_mem := ?_
      union_mem := ?_ }
  · -- Complement swaps the finite and cofinite branches.
    intro s hs
    rcases hs with hs | hs <;> simp [MeasureTheory.finiteOrCofiniteFamily, hs]
  · -- A union is finite if both parts are finite, and otherwise it is cofinite.
    intro s t hs ht
    rcases hs with hs | hs
    · rcases ht with ht | ht
      · exact Or.inl (hs.union ht)
      · exact Or.inr <| Set.Finite.subset ht <| by
          intro x hx hxt
          exact hx (Or.inr hxt)
    · rcases ht with ht | ht
      · exact Or.inr <| Set.Finite.subset hs <| by
          intro x hx hsx
          exact hx (Or.inl hsx)
      · have hsubset : (s ∪ t)ᶜ ⊆ sᶜ ∪ tᶜ := by
          intro x hx
          exact Or.inl fun hsx ↦ hx (Or.inl hsx)
        exact Or.inr <| Set.Finite.subset (hs.union ht) hsubset

/-- On an infinite space,
`generateFrom` adds new sets to the finite-or-cofinite family. -/
theorem MeasureTheory.generateFrom_finiteCofiniteFamily_ne_self (Ω : Type u) [Nonempty Ω] [Infinite Ω] :
    {s : Set Ω | MeasurableSet[generateFrom (MeasureTheory.finiteOrCofiniteFamily Ω)] s} ≠
      MeasureTheory.finiteOrCofiniteFamily Ω := by
  classical
  let e : ℕ ↪ Ω := Infinite.natEmbedding Ω
  let evenPart : Set Ω := Set.range fun n : ℕ ↦ e (2 * n)
  let oddPart : Set Ω := Set.range fun n : ℕ ↦ e (2 * n + 1)
  have hSingletonMeas :
      ∀ x : Ω, MeasurableSet[generateFrom (MeasureTheory.finiteOrCofiniteFamily Ω)] ({x} : Set Ω) := by
    intro x
    have hComplGen : ({x} : Set Ω)ᶜ ∈ MeasureTheory.finiteOrCofiniteFamily Ω := by
      right
      simp
    -- Singletons are complements of generator sets.
    simpa using (MeasurableSpace.measurableSet_generateFrom hComplGen).compl
  have hEvenMeas : MeasurableSet[generateFrom (MeasureTheory.finiteOrCofiniteFamily Ω)] evenPart := by
    have hEq : evenPart = ⋃ n, ({e (2 * n)} : Set Ω) := by
      ext x
      simp [evenPart]
    rw [hEq]
    exact MeasurableSet.iUnion fun n ↦ hSingletonMeas (e (2 * n))
  have hEvenInfinite : evenPart.Infinite := by
    have hInj : Function.Injective (fun n : ℕ ↦ e (2 * n)) := by
      intro m n h
      apply e.injective at h
      omega
    simpa [evenPart] using Set.infinite_range_of_injective hInj
  have hOddInfinite : oddPart.Infinite := by
    have hInj : Function.Injective (fun n : ℕ ↦ e (2 * n + 1)) := by
      intro m n h
      apply e.injective at h
      omega
    simpa [oddPart] using Set.infinite_range_of_injective hInj
  have hOddSubset : oddPart ⊆ evenPartᶜ := by
    intro x hx
    rw [Set.mem_compl_iff]
    intro hEven
    rcases hx with ⟨n, rfl⟩
    rcases hEven with ⟨m, hm⟩
    apply e.injective at hm
    omega
  have hEvenNotMem : evenPart ∉ MeasureTheory.finiteOrCofiniteFamily Ω := by
    intro hEven
    rcases hEven with hEvenFinite | hEvenComplFinite
    · exact hEvenInfinite.not_finite hEvenFinite
    · exact (hOddInfinite.mono hOddSubset).not_finite hEvenComplFinite
  intro hEq
  -- The even image of the natural embedding is generated-measurable but neither
  -- finite nor cofinite.
  have hEvenMem : evenPart ∈ MeasureTheory.finiteOrCofiniteFamily Ω := by
    rw [← hEq]
    exact hEvenMeas
  exact hEvenNotMem hEvenMem

/-- On an infinite nonempty space, the finite-or-cofinite family is not a
sigma-algebra. -/
theorem MeasureTheory.not_isSigmaAlgebra_finiteCofiniteFamily (Ω : Type u) [Nonempty Ω] [Infinite Ω] :
    ¬ MeasureTheory.IsSigmaAlgebra (MeasureTheory.finiteOrCofiniteFamily Ω) := by
  intro hSigma
  exact MeasureTheory.generateFrom_finiteCofiniteFamily_ne_self Ω
    hSigma.generateFrom_eq
