/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import ReasLib.MeasureTheory.Measure.NullSingleton

/-!
# Cuts of measures on the real line

A measure on the real line that vanishes on singletons is σ-finite if every cut
has an open ray of finite mass. The proof covers the line by countably many
finite-mass rays, together with a possible singleton at the transition point.
Consequently, a measure on a standard Borel space that vanishes on singletons
and fails to be σ-finite admits a cut along its measurable embedding into the
real line with infinite mass on both sides.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 8.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- For a real measure that vanishes on singletons, a closed left ray has finite mass
if and only if the corresponding open left ray has finite mass. -/
private lemma measure_Iic_lt_top_iff_measure_Iio_lt_top (ρ : Measure ℝ) [NullSingletonClass ρ] (x : ℝ) :
    ρ (Set.Iic x) < ⊤ ↔ ρ (Set.Iio x) < ⊤ := by
  -- atom-freeness identifies the two restrictions because the boundary singleton
  -- carries zero mass.
  rw [measure_congr (Iio_ae_eq_Iic (μ := ρ) (a := x))]

/-- A real measure that vanishes on singletons is sigma-finite if at every cut at least one
of the two open rays has finite mass. -/
lemma sigmaFinite_of_finite_sided_cuts (ρ : Measure ℝ) [NullSingletonClass ρ]
    (hside : ∀ x : ℝ, ρ (Set.Iio x) < ⊤ ∨ ρ (Set.Ioi x) < ⊤) : SigmaFinite ρ := by
  classical
  by_cases hallLeft : ∀ x : ℝ, ρ (Set.Iio x) < ⊤
  · let cover : Set (Set ℝ) := Set.range fun n : ℕ => Set.Iio (n : ℝ)
    have hcount : cover.Countable := Set.countable_range _
    have hfinite : ∀ s ∈ cover, ρ s < ⊤ := by
      intro s hs
      rcases hs with ⟨n, rfl⟩
      exact hallLeft n
    have hcover : ⋃₀ cover = Set.univ := by
      ext x
      constructor
      · intro _
        simp
      · intro _
        obtain ⟨n, hn⟩ := exists_nat_gt x
        exact Set.mem_sUnion.2 ⟨Set.Iio (n : ℝ), ⟨n, rfl⟩, hn⟩
    exact Measure.sigmaFinite_of_countable hcount hfinite hcover
  by_cases hallRight : ∀ x : ℝ, ρ (Set.Ioi x) < ⊤
  · let cover : Set (Set ℝ) := Set.range fun n : ℕ => Set.Ioi (-(n : ℝ))
    have hcount : cover.Countable := Set.countable_range _
    have hfinite : ∀ s ∈ cover, ρ s < ⊤ := by
      intro s hs
      rcases hs with ⟨n, rfl⟩
      exact hallRight (-(n : ℝ))
    have hcover : ⋃₀ cover = Set.univ := by
      ext x
      constructor
      · intro _
        simp
      · intro _
        obtain ⟨n, hn⟩ := exists_nat_gt (-x)
        have hmem : -(n : ℝ) < x := by linarith
        exact Set.mem_sUnion.2 ⟨Set.Ioi (-(n : ℝ)), ⟨n, rfl⟩, hmem⟩
    exact Measure.sigmaFinite_of_countable hcount hfinite hcover
  obtain ⟨xRight, hxRight⟩ := not_forall.mp hallLeft
  obtain ⟨xLeft, hxLeft⟩ := not_forall.mp hallRight
  let leftFinite : Set ℝ := {x : ℝ | ρ (Set.Iio x) < ⊤}
  have hleft_nonempty : leftFinite.Nonempty := by
    rcases hside xLeft with hx | hx
    · exact ⟨xLeft, hx⟩
    · exact (hxLeft hx).elim
  have hleft_bdd : BddAbove leftFinite := by
    refine ⟨xRight, ?_⟩
    intro y hy
    by_contra hyx
    have hyx' : xRight < y := lt_of_not_ge hyx
    have hsubset : Set.Iio xRight ⊆ Set.Iio y := by
      intro z hz
      exact lt_trans hz hyx'
    exact hxRight ((measure_mono hsubset).trans_lt hy)
  let c : ℝ := sSup leftFinite
  have hleft_of_lt : ∀ {x : ℝ}, x < c → ρ (Set.Iio x) < ⊤ := by
    intro x hx
    rcases (lt_csSup_iff hleft_bdd hleft_nonempty).1 (by simpa [c] using hx) with
      ⟨y, hy, hxy⟩
    have hsubset : Set.Iio x ⊆ Set.Iio y := by
      intro z hz
      exact lt_trans hz hxy
    exact (measure_mono hsubset).trans_lt hy
  have hright_of_gt : ∀ {x : ℝ}, c < x → ρ (Set.Ioi x) < ⊤ := by
    intro x hx
    have hx_not_mem : x ∉ leftFinite := by
      exact notMem_of_csSup_lt (by simpa [c] using hx) hleft_bdd
    exact (hside x).resolve_left hx_not_mem
  let leftSeq : ℕ → Set ℝ := fun n ↦ Set.Iio (c - 1 / ((n : ℝ) + 1))
  let rightSeq : ℕ → Set ℝ := fun n ↦ Set.Ioi (c + 1 / ((n : ℝ) + 1))
  let cover : Set (Set ℝ) :=
    Set.range leftSeq ∪ Set.range rightSeq ∪ Set.singleton ({c} : Set ℝ)
  have hcount : cover.Countable := by
    refine ((Set.countable_range leftSeq).union (Set.countable_range rightSeq)).union ?_
    exact (Set.finite_singleton ({c} : Set ℝ)).countable
  have hfinite : ∀ s ∈ cover, ρ s < ⊤ := by
    intro s hs
    rcases hs with hs | hs
    · rcases hs with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        exact hleft_of_lt (by linarith [hpos])
      · have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        exact hright_of_gt (by linarith [hpos])
    · rcases hs with rfl
      simp
  have hcover : ⋃₀ cover = Set.univ := by
    ext x
    constructor
    · intro _
      simp
    · intro _
      by_cases hxc : x < c
      · have hε : 0 < c - x := sub_pos.mpr hxc
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        have hxmem : x < c - 1 / ((n : ℝ) + 1) := by linarith
        exact Set.mem_sUnion.2 ⟨leftSeq n, Or.inl (Or.inl ⟨n, rfl⟩), hxmem⟩
      · by_cases hcx : c < x
        · have hε : 0 < x - c := sub_pos.mpr hcx
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          have hxmem : c + 1 / ((n : ℝ) + 1) < x := by linarith
          exact Set.mem_sUnion.2 ⟨rightSeq n, Or.inl (Or.inr ⟨n, rfl⟩), hxmem⟩
        · have hxeq : x = c := le_antisymm (not_lt.mp hcx) (not_lt.mp hxc)
          subst hxeq
          exact Set.mem_sUnion.2 ⟨({c} : Set ℝ), Or.inr rfl, by simp⟩
  exact Measure.sigmaFinite_of_countable hcount hfinite hcover

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E]

/-- A measure on a standard Borel space that vanishes on singletons and is not sigma-finite
admits a cut under `embeddingReal E` where the preimages of the closed left and open right rays
both have infinite mass. -/
lemma exists_embeddingReal_cut_measure_eq_top_of_not_sigmaFinite (ν : Measure E) [NullSingletonClass ν]
    (hν : ¬ SigmaFinite ν) :
    ∃ x : ℝ,
      ν ((embeddingReal E) ⁻¹' Set.Iic x) = ⊤ ∧
      ν ((embeddingReal E) ⁻¹' Set.Ioi x) = ⊤ := by
  by_contra hcut
  let ρ : Measure ℝ := ν.map (embeddingReal E)
  have hρ : NullSingletonClass ρ := (measurableEmbedding_embeddingReal E).nullSingletonClass_map ν
  have hside : ∀ x : ℝ, ρ (Set.Iio x) < ⊤ ∨ ρ (Set.Ioi x) < ⊤ := by
    intro x
    -- if both sides were infinite at `x`, that would already be the forbidden cut.
    by_cases hleft : ν ((embeddingReal E) ⁻¹' Set.Iic x) = ⊤
    · right
      have hright : ν ((embeddingReal E) ⁻¹' Set.Ioi x) ≠ ⊤ := by
        intro hright
        exact hcut ⟨x, hleft, hright⟩
      simpa [ρ, Measure.map_apply (measurable_embeddingReal E) measurableSet_Ioi] using
        (Ne.lt_top hright)
    · left
      have hmapLeft : ρ (Set.Iic x) < ⊤ := by
        simpa [ρ, Measure.map_apply (measurable_embeddingReal E) measurableSet_Iic] using
          (Ne.lt_top hleft)
      exact (@measure_Iic_lt_top_iff_measure_Iio_lt_top ρ hρ x).1 hmapLeft
  have hσρ : SigmaFinite ρ := @sigmaFinite_of_finite_sided_cuts ρ hρ hside
  exact hν (SigmaFinite.of_map ν (measurable_embeddingReal E).aemeasurable hσρ)

end MeasureTheory
