/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
public import ReasLib.Analysis.Convex.EpigraphHull
public import ReasLib.Analysis.Convex.InfimalConvolution

/-!
# Convex hulls of functions by infimal convolution

The convex hull of a finite nonempty family of proper extended-real convex
functions is the pointwise infimum, over weights in the unit simplex, of the
infimal convolutions of the corresponding right scalar multiples. For two
functions on real coordinate space, the hull value is also the infimum of
heights in the unit-scale slice of the sum of the scaled epigraphs.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 5.
-/

public section

/-- The convex hull of a finite family of proper convex functions is the pointwise
infimum of the infimal convolutions of their right scalar multiples over all nonnegative
weights summing to one. -/
theorem convexHullFunctionFamily_eq_sInf_infimalConvolution_rightScalarMultiple
    {n m : Nat} {f : Fin m → (Fin n → Real) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (f i)) :
    ∀ x : Fin n → Real,
      convexHullFunctionFamily f x =
        sInf { z : EReal |
          ∃ lam : Fin m → Real,
            (∀ i, 0 ≤ lam i) ∧
            (Finset.univ.sum (fun i => lam i) = 1) ∧
            z = infimalConvolutionFamily (fun i => rightScalarMultiple (f i) (lam i)) x } := by
  classical
  intro x
  let A : Set EReal :=
    { z : EReal |
      ∃ lam : Fin m → Real,
        (∀ i, 0 ≤ lam i) ∧
        (Finset.univ.sum (fun i => lam i) = 1) ∧
        z = infimalConvolutionFamily (fun i => rightScalarMultiple (f i) (lam i)) x }
  let B : Set EReal :=
    { z : EReal |
      ∃ (lam : Fin m → Real) (x' : Fin m → (Fin n → Real)),
        (∀ i, 0 ≤ lam i) ∧
        (Finset.univ.sum (fun i => lam i) = 1) ∧
        (Finset.univ.sum (fun i => lam i • x' i) = x) ∧
        z = Finset.univ.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) }
  let Blam : (Fin m → Real) → Set EReal := fun lam =>
    { z : EReal |
      ∃ x' : Fin m → (Fin n → Real),
        (Finset.univ.sum (fun i => lam i • x' i) = x) ∧
        z = Finset.univ.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) }
  have hconv :
      convexHullFunctionFamily f x = sInf B := by
    simpa [B] using
      (convexHullFunctionFamily_eq_sInf_convexCombination_univ (f := f) hf x)
  have hBA : sInf B = sInf A := by
    apply le_antisymm
    · refine le_sInf ?_
      intro z hz
      rcases hz with ⟨lam, hlam, hsum1, rfl⟩
      have hconv_lam :
          infimalConvolutionFamily (fun i => rightScalarMultiple (f i) (lam i)) x =
            sInf (Blam lam) := by
        simpa [Blam] using
          (infimalConvolutionFamily_rightScalarMultiple_eq_sInf (f := f) (lam := lam) (hf := hf)
            hlam x)
      have hle : sInf B ≤ sInf (Blam lam) := by
        refine le_sInf ?_
        intro z hz
        refine sInf_le ?_
        rcases hz with ⟨x', hsumx, rfl⟩
        exact ⟨lam, x', hlam, hsum1, hsumx, rfl⟩
      simpa [hconv_lam] using hle
    · refine le_sInf ?_
      intro z hz
      rcases hz with ⟨lam, x', hlam, hsum1, hsumx, rfl⟩
      have hconv_lam :
          infimalConvolutionFamily (fun i => rightScalarMultiple (f i) (lam i)) x =
            sInf (Blam lam) := by
        simpa [Blam] using
          (infimalConvolutionFamily_rightScalarMultiple_eq_sInf (f := f) (lam := lam) (hf := hf)
            hlam x)
      have hA_le : sInf A ≤ sInf (Blam lam) := by
        refine sInf_le ?_
        refine ⟨lam, hlam, hsum1, ?_⟩
        simp [hconv_lam]
      have hle :
          sInf (Blam lam) ≤
            Finset.univ.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) := by
        refine sInf_le ?_
        exact ⟨x', hsumx, rfl⟩
      exact le_trans hA_le hle
  calc
    convexHullFunctionFamily f x = sInf B := hconv
    _ = sInf A := hBA

private lemma mem_unitScaleHullSlice_iff {n : Nat} {f1 f2 : (Fin n → Real) → EReal} :
    let K1 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f1
    let K2 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f2
    let K : Set (ℝ × (Fin n → Real) × EReal) :=
      { p | let lam := p.1; let x := p.2.1; let μ := p.2.2;
            ∃ lam1 lam2 : ℝ, 0 ≤ lam1 ∧ 0 ≤ lam2 ∧
              ∃ μ1 μ2 : EReal, ∃ x1 x2 : Fin n → Real,
                lam = lam1 + lam2 ∧ μ = μ1 + μ2 ∧ x = x1 + x2 ∧
                  (lam1, x1, μ1) ∈ K1 ∧ (lam2, x2, μ2) ∈ K2 }
    let F : Set ((Fin n → Real) × EReal) :=
      { p | ((1 : ℝ), p.1, p.2) ∈ K }
    ∀ {x : Fin n → Real} {μ : EReal}, (x, μ) ∈ F ↔
      ∃ lam1 lam2 : ℝ, 0 ≤ lam1 ∧ 0 ≤ lam2 ∧
        ∃ μ1 μ2 : EReal, ∃ x1 x2 : Fin n → Real,
          (1 : ℝ) = lam1 + lam2 ∧ μ = μ1 + μ2 ∧ x = x1 + x2 ∧
            (0 ≤ lam1 ∧ rightScalarMultiple f1 lam1 x1 ≤ μ1) ∧
            (0 ≤ lam2 ∧ rightScalarMultiple f2 lam2 x2 ≤ μ2) := by
  rfl

private lemma exists_weighted_sum_le_of_mem_unitScaleHullSlice {n : Nat} {f1 f2 : (Fin n → Real) → EReal} :
    let K1 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f1
    let K2 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f2
    let K : Set (ℝ × (Fin n → Real) × EReal) :=
      { p | let lam := p.1; let x := p.2.1; let μ := p.2.2;
            ∃ lam1 lam2 : ℝ, 0 ≤ lam1 ∧ 0 ≤ lam2 ∧
              ∃ μ1 μ2 : EReal, ∃ x1 x2 : Fin n → Real,
                lam = lam1 + lam2 ∧ μ = μ1 + μ2 ∧ x = x1 + x2 ∧
                  (lam1, x1, μ1) ∈ K1 ∧ (lam2, x2, μ2) ∈ K2 }
    let F : Set ((Fin n → Real) × EReal) :=
      { p | ((1 : ℝ), p.1, p.2) ∈ K }
    ∀ {x : Fin n → Real} {μ : EReal}, (x, μ) ∈ F →
      ∃ lam1 lam2 : ℝ, 0 ≤ lam1 ∧ 0 ≤ lam2 ∧ lam1 + lam2 = 1 ∧
        ∃ x1 x2 : Fin n → Real, x1 + x2 = x ∧
          rightScalarMultiple f1 lam1 x1 + rightScalarMultiple f2 lam2 x2 ≤ μ := by
  dsimp only
  intro x μ hmem
  rcases
      (mem_unitScaleHullSlice_iff (f1 := f1) (f2 := f2) (x := x) (μ := μ)).1 hmem with
    ⟨lam1, lam2, hlam1, hlam2, μ1, μ2, x1, x2, hlam, hμ, hx, hK1, hK2⟩
  rcases hK1 with ⟨_, hμ1⟩
  rcases hK2 with ⟨_, hμ2⟩
  refine ⟨lam1, lam2, hlam1, hlam2, hlam.symm, x1, x2, hx.symm, ?_⟩
  have hsum_le :
      rightScalarMultiple f1 lam1 x1 + rightScalarMultiple f2 lam2 x2 ≤ μ1 + μ2 :=
    add_le_add hμ1 hμ2
  simpa [hμ] using hsum_le

private lemma mem_unitScaleHullSlice_of_exact_weighted_sum {n : Nat} {f1 f2 : (Fin n → Real) → EReal} :
    let K1 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f1
    let K2 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f2
    let K : Set (ℝ × (Fin n → Real) × EReal) :=
      { p | let lam := p.1; let x := p.2.1; let μ := p.2.2;
            ∃ lam1 lam2 : ℝ, 0 ≤ lam1 ∧ 0 ≤ lam2 ∧
              ∃ μ1 μ2 : EReal, ∃ x1 x2 : Fin n → Real,
                lam = lam1 + lam2 ∧ μ = μ1 + μ2 ∧ x = x1 + x2 ∧
                  (lam1, x1, μ1) ∈ K1 ∧ (lam2, x2, μ2) ∈ K2 }
    let F : Set ((Fin n → Real) × EReal) :=
      { p | ((1 : ℝ), p.1, p.2) ∈ K }
    ∀ {x x1 x2 : Fin n → Real} {lam1 lam2 : ℝ},
      0 ≤ lam1 → 0 ≤ lam2 → lam1 + lam2 = 1 → x1 + x2 = x →
        (x, rightScalarMultiple f1 lam1 x1 + rightScalarMultiple f2 lam2 x2) ∈ F := by
  dsimp only
  intro x x1 x2 lam1 lam2 hlam1 hlam2 hsum hsumx
  refine
    (mem_unitScaleHullSlice_iff (f1 := f1) (f2 := f2) (x := x)
        (μ := rightScalarMultiple f1 lam1 x1 + rightScalarMultiple f2 lam2 x2)).2 ?_
  refine ⟨lam1, lam2, hlam1, hlam2, rightScalarMultiple f1 lam1 x1,
    rightScalarMultiple f2 lam2 x2, x1, x2, hsum.symm, rfl, hsumx.symm, ?_, ?_⟩
  · exact ⟨hlam1, le_rfl⟩
  · exact ⟨hlam2, le_rfl⟩

private lemma sInf_unitScaleHullSlice_eq_sInf_weighted_sum {n : Nat} {f1 f2 : (Fin n → Real) → EReal} :
    let K1 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f1
    let K2 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f2
    let K : Set (ℝ × (Fin n → Real) × EReal) :=
      { p | let lam := p.1; let x := p.2.1; let μ := p.2.2;
            ∃ lam1 lam2 : ℝ, 0 ≤ lam1 ∧ 0 ≤ lam2 ∧
              ∃ μ1 μ2 : EReal, ∃ x1 x2 : Fin n → Real,
                lam = lam1 + lam2 ∧ μ = μ1 + μ2 ∧ x = x1 + x2 ∧
                  (lam1, x1, μ1) ∈ K1 ∧ (lam2, x2, μ2) ∈ K2 }
    let F : Set ((Fin n → Real) × EReal) :=
      { p | ((1 : ℝ), p.1, p.2) ∈ K }
    ∀ x : Fin n → Real,
      sInf { μ : EReal | (x, μ) ∈ F } =
        sInf { z : EReal |
          ∃ lam1 lam2 : ℝ, 0 ≤ lam1 ∧ 0 ≤ lam2 ∧ lam1 + lam2 = 1 ∧
            ∃ x1 x2 : Fin n → Real, x1 + x2 = x ∧
              z = rightScalarMultiple f1 lam1 x1 + rightScalarMultiple f2 lam2 x2 } := by
  dsimp only
  intro x
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    intro z hz
    rcases hz with ⟨lam1, lam2, hlam1, hlam2, hsum, x1, x2, hsumx, rfl⟩
    refine sInf_le ?_
    exact
      mem_unitScaleHullSlice_of_exact_weighted_sum (f1 := f1) (f2 := f2) (x := x)
        (x1 := x1) (x2 := x2) (lam1 := lam1) (lam2 := lam2)
        hlam1 hlam2 hsum hsumx
  · refine le_sInf ?_
    intro μ hμ
    rcases
        exists_weighted_sum_le_of_mem_unitScaleHullSlice (f1 := f1) (f2 := f2) (x := x) (μ := μ) hμ with
      ⟨lam1, lam2, hlam1, hlam2, hsum, x1, x2, hsumx, hle⟩
    have hle' :
        sInf { z : EReal |
          ∃ lam1 lam2 : ℝ, 0 ≤ lam1 ∧ 0 ≤ lam2 ∧ lam1 + lam2 = 1 ∧
            ∃ x1 x2 : Fin n → Real, x1 + x2 = x ∧
              z = rightScalarMultiple f1 lam1 x1 + rightScalarMultiple f2 lam2 x2 } ≤
          rightScalarMultiple f1 lam1 x1 + rightScalarMultiple f2 lam2 x2 := by
      refine sInf_le ?_
      exact ⟨lam1, lam2, hlam1, hlam2, hsum, x1, x2, hsumx, rfl⟩
    exact le_trans hle' hle

private lemma sInf_weighted_pair_eq_sInf_infimalConvolutionFamily {n : Nat} {f1 f2 : (Fin n → Real) → EReal} :
    ∀ x : Fin n → Real,
      sInf { z : EReal |
        ∃ lam1 lam2 : ℝ, 0 ≤ lam1 ∧ 0 ≤ lam2 ∧ lam1 + lam2 = 1 ∧
          ∃ x1 x2 : Fin n → Real, x1 + x2 = x ∧
            z = rightScalarMultiple f1 lam1 x1 + rightScalarMultiple f2 lam2 x2 } =
        sInf { z : EReal |
          ∃ lam : Fin 2 → Real,
            (∀ i, 0 ≤ lam i) ∧
            (Finset.univ.sum (fun i => lam i) = 1) ∧
            z = infimalConvolutionFamily
              (fun i => rightScalarMultiple (if i = 0 then f1 else f2) (lam i)) x } := by
  intro x
  let fs (lam : Fin 2 → ℝ) (i : Fin 2) :=
    rightScalarMultiple (if i = 0 then f1 else f2) (lam i)
  let B (lam : Fin 2 → ℝ) : Set EReal :=
    {z | ∃ x1 x2 : Fin n → Real, x1 + x2 = x ∧ z = fs lam 0 x1 + fs lam 1 x2}
  have hB (lam : Fin 2 → ℝ) : infimalConvolutionFamily (fs lam) x = sInf (B lam) := by
    have hfs : (fun i : Fin 2 => if i = 0 then fs lam 0 else fs lam 1) = fs lam := by
      funext i
      fin_cases i <;> rfl
    calc
      infimalConvolutionFamily (fs lam) x =
          infimalConvolutionFamily (fun i : Fin 2 => if i = 0 then fs lam 0 else fs lam 1) x :=
        congrArg (fun family => infimalConvolutionFamily family x) hfs.symm
      _ = infimal_convolution (fs lam 0) (fs lam 1) x :=
        congrFun (infimal_convolution_eq_family_two (fs lam 0) (fs lam 1)).symm x
      _ = sInf (B lam) := infimal_convolution_eq_sInf_add (fs lam 0) (fs lam 1) x
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨lam, hnonneg, hsum, rfl⟩
    change _ ≤ infimalConvolutionFamily (fs lam) x
    rw [hB]
    refine le_sInf ?_
    rintro _ ⟨x1, x2, hx, rfl⟩
    exact sInf_le ⟨lam 0, lam 1, hnonneg 0, hnonneg 1,
      by simpa [Fin.sum_univ_two] using hsum, x1, x2, hx, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨lam1, lam2, h1, h2, hsum, x1, x2, hx, rfl⟩
    let lam : Fin 2 → ℝ := fun i => if i = 0 then lam1 else lam2
    have hnonneg (i : Fin 2) : 0 ≤ lam i := by
      fin_cases i
      · simpa [lam] using h1
      · simpa [lam] using h2
    have hlam : Finset.univ.sum lam = 1 := by
      simpa [Fin.sum_univ_two, lam] using hsum
    refine le_trans (b := infimalConvolutionFamily (fs lam) x) ?_ ?_
    · exact sInf_le ⟨lam, hnonneg, hlam, rfl⟩
    · rw [hB]
      exact sInf_le (s := B lam) ⟨x1, x2, hx, rfl⟩

/-- The convex hull of two proper convex functions is the infimum of the heights in the
scale-one slice of the sum of their scaled epigraphs, where the two nonnegative scales
sum to one. -/
theorem convexHullFunctionPair_eq_inf_unitScaleEpigraphSum {n : Nat} {f1 f2 : (Fin n → Real) → EReal}
    (hf1 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f1)
    (hf2 : ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f2) :
    let K1 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f1
    let K2 : Set (ℝ × (Fin n → Real) × EReal) :=
      rightScalarMultipleEpigraph f2
    let K : Set (ℝ × (Fin n → Real) × EReal) :=
      { p | let lam := p.1; let x := p.2.1; let μ := p.2.2;
            ∃ lam1 lam2 : ℝ, 0 ≤ lam1 ∧ 0 ≤ lam2 ∧
              ∃ μ1 μ2 : EReal, ∃ x1 x2 : Fin n → Real,
                lam = lam1 + lam2 ∧ μ = μ1 + μ2 ∧ x = x1 + x2 ∧
                  (lam1, x1, μ1) ∈ K1 ∧ (lam2, x2, μ2) ∈ K2 }
    let F : Set ((Fin n → Real) × EReal) :=
      { p | ((1 : ℝ), p.1, p.2) ∈ K }
    let f : (Fin n → Real) → EReal :=
      fun x => sInf { μ : EReal | (x, μ) ∈ F }
    f = convexHullFunctionFamily (fun i : Fin 2 => if i = 0 then f1 else f2) := by
  funext x
  let fi : Fin 2 → (Fin n → Real) → EReal := fun i => if i = 0 then f1 else f2
  have hfi : ∀ i, ProperConvexFunctionOn Set.univ (fi i) := by
    intro i
    fin_cases i
    · simpa [fi] using hf1
    · simpa [fi] using hf2
  exact (sInf_unitScaleHullSlice_eq_sInf_weighted_sum (f1 := f1) (f2 := f2) x).trans
    ((sInf_weighted_pair_eq_sInf_infimalConvolutionFamily (f1 := f1) (f2 := f2) x).trans
      (convexHullFunctionFamily_eq_sInf_infimalConvolution_rightScalarMultiple hfi x).symm)
