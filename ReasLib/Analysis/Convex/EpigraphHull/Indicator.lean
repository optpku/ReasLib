/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EpigraphHull
public import ReasLib.Analysis.Convex.ExtendedIndicator

/-!
# Convex hulls of indicator functions

The convex hull of a family of extended-real indicator functions on
`ℝⁿ` is the indicator of the convex hull of the union of their sets.
The epigraph of each indicator is the product of its set with the
nonnegative half-line, so taking the convex hull acts on the set
coordinate while preserving the vertical half-line.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

public section

/-- The convex hull of indicator functions is the indicator of the convex hull of the union. -/
lemma ERealConvex.convexHullFamily_extendedIndicator
    {n : ℕ} {ι : Sort _} (C : ι → Set (Fin n → ℝ)) :
    convexHullFunctionFamily (fun i ↦ extendedIndicator (C i)) =
      extendedIndicator (convexHull ℝ (⋃ i, C i)) := by
  classical
  funext x
  let S : Set ((Fin n → ℝ) × ℝ) :=
    ⋃ i, epigraph (Set.univ : Set (Fin n → ℝ)) (extendedIndicator (C i))
  let Sx : Set ℝ := {μ : ℝ | (x, μ) ∈ convexHull ℝ S}
  have hsubset0 : S ⊆ {p : (Fin n → ℝ) × ℝ | 0 ≤ p.2} := by
    intro p hp
    rcases Set.mem_iUnion.1 hp with ⟨i, hi⟩
    have hle :
        extendedIndicator (C i) p.1 ≤ (p.2 : EReal) :=
      (mem_epigraph_univ_iff (f := extendedIndicator (C i))).1 hi
    by_cases hp1 : p.1 ∈ C i
    · have hle' := hle
      simp [extendedIndicator, hp1] at hle'
      exact hle'
    · have hle' := hle
      simp [extendedIndicator, hp1] at hle'
  have hconv0 : Convex ℝ {p : (Fin n → ℝ) × ℝ | 0 ≤ p.2} := by
    intro p hp q hq a b ha hb hsum
    have hp0 : 0 ≤ p.2 := hp
    have hq0 : 0 ≤ q.2 := hq
    have hnonneg : 0 ≤ a * p.2 + b * q.2 := by nlinarith
    have hnonneg' : 0 ≤ a • p.2 + b • q.2 := by
      simpa [smul_eq_mul] using hnonneg
    simpa [Prod.snd_add] using hnonneg'
  have hS_nonneg : convexHull ℝ S ⊆ {p : (Fin n → ℝ) × ℝ | 0 ≤ p.2} :=
    convexHull_min hsubset0 hconv0
  have hx_of_mem :
      ∀ μ, (x, μ) ∈ convexHull ℝ S → x ∈ convexHull ℝ (⋃ i, C i) := by
    intro μ hmem
    let fst : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.fst ℝ (Fin n → ℝ) ℝ
    have himage :
        fst '' convexHull ℝ S = convexHull ℝ (fst '' S) := by
      simpa using (LinearMap.image_convexHull (f := fst) (s := S))
    have hxmem : x ∈ fst '' convexHull ℝ S := by
      exact ⟨(x, μ), hmem, rfl⟩
    have hxmem' : x ∈ convexHull ℝ (fst '' S) := by
      simpa [himage] using hxmem
    have himageS : fst '' S = ⋃ i, C i := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        rcases Set.mem_iUnion.1 hp with ⟨i, hi⟩
        have hle :
            extendedIndicator (C i) p.1 ≤ (p.2 : EReal) :=
          (mem_epigraph_univ_iff (f := extendedIndicator (C i))).1 hi
        by_cases hp1 : p.1 ∈ C i
        · exact Set.mem_iUnion.2 ⟨i, hp1⟩
        · have hle' := hle
          simp [extendedIndicator, hp1] at hle'
      · intro hy
        rcases Set.mem_iUnion.1 hy with ⟨i, hyi⟩
        refine ⟨(y, 0), ?_, rfl⟩
        refine Set.mem_iUnion.2 ⟨i, ?_⟩
        apply (mem_epigraph_univ_iff (f := extendedIndicator (C i))).2
        simp [extendedIndicator, hyi]
    simpa [himageS] using hxmem'
  by_cases hx : x ∈ convexHull ℝ (⋃ i, C i)
  · have hmem0 : (0 : ℝ) ∈ Sx := by
      have hmem : (x, (0 : ℝ)) ∈ convexHull ℝ S := by
        let inl : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) × ℝ :=
          LinearMap.inl ℝ (Fin n → ℝ) ℝ
        have hximg : (x, (0 : ℝ)) ∈ inl '' convexHull ℝ (⋃ i, C i) := by
          refine ⟨x, hx, ?_⟩
          simp [inl]
        have himage :
            inl '' convexHull ℝ (⋃ i, C i) =
              convexHull ℝ (inl '' (⋃ i, C i)) := by
          simpa using (LinearMap.image_convexHull (f := inl) (s := ⋃ i, C i))
        have hximg' : (x, (0 : ℝ)) ∈ convexHull ℝ (inl '' (⋃ i, C i)) := by
          simpa [himage] using hximg
        have hsubset : inl '' (⋃ i, C i) ⊆ S := by
          intro p hp
          rcases hp with ⟨y, hy, rfl⟩
          rcases Set.mem_iUnion.1 hy with ⟨i, hyi⟩
          refine Set.mem_iUnion.2 ⟨i, ?_⟩
          apply (mem_epigraph_univ_iff (f := extendedIndicator (C i))).2
          simp [extendedIndicator, hyi]
        exact (convexHull_mono hsubset) hximg'
      exact hmem
    have hle0 :
        sInf ((fun μ : ℝ ↦ (μ : EReal)) '' Sx) ≤ (0 : EReal) := by
      refine sInf_le ?_
      exact ⟨0, hmem0, rfl⟩
    have hge0 :
        (0 : EReal) ≤ sInf ((fun μ : ℝ ↦ (μ : EReal)) '' Sx) := by
      refine le_sInf ?_
      intro z hz
      rcases hz with ⟨μ, hμ, rfl⟩
      have hμ0 : 0 ≤ μ := by
        have hmem : (x, μ) ∈ convexHull ℝ S := hμ
        have hmem' : (x, μ) ∈ {p : (Fin n → ℝ) × ℝ | 0 ≤ p.2} :=
          hS_nonneg hmem
        simpa using hmem'
      exact (EReal.coe_le_coe_iff).2 hμ0
    have hEq :
        sInf ((fun μ : ℝ ↦ (μ : EReal)) '' Sx) = (0 : EReal) :=
      le_antisymm hle0 hge0
    rw [extendedIndicator_of_mem hx]
    exact hEq
  · have hSempty : Sx = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro μ hμ
      exact hx (hx_of_mem μ hμ)
    rw [extendedIndicator_of_not_mem hx]
    change sInf ((fun μ : ℝ ↦ (μ : EReal)) '' Sx) = ⊤
    simp [hSempty]
