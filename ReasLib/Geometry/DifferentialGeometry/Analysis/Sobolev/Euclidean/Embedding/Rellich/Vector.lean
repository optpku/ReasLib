/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}

theorem rellich_kondrachov_W01p_seq_coordinates
    {ι : Type*} [Finite ι]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    (u : ι → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu_mem : ∀ i n, DeGiorgi.MemW01p p (u i n) Ω)
    (R : ι → ℝ)
    (hu_bdd_fun : ∀ i n, eLpNorm (u i n) p (volume.restrict Ω) ≤ ENNReal.ofReal (R i))
    (hu_bdd_grad : ∀ i n, ∑ j : Fin d,
      eLpNorm (fun x => (Classical.choose (hu_mem i n).2).weakGrad x j)
        p (volume.restrict Ω) ≤ ENNReal.ofReal (R i)) :
    ∃ (φ : ℕ → ℕ) (v : ι → EuclideanSpace ℝ (Fin d) → ℝ), StrictMono φ ∧
      (∀ i, MemLp (v i) p (volume.restrict Ω)) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => u i (φ n) x - v i x) p
        (volume.restrict Ω)) atTop (𝓝 0) := by
  refine exists_diagonal_extraction_lp (s := u) (μ := fun _ => volume.restrict Ω) (p := p) ?_
  intro i ψ _
  exact rellich_kondrachov_W01p_seq
    (u := fun n => u i (ψ n)) (R := R i) hΩ_open hΩ_bdd hp_one hp_top
    (fun n => hu_mem i (ψ n)) (fun n => hu_bdd_fun i (ψ n)) (fun n => hu_bdd_grad i (ψ n))

theorem rellich_kondrachov_W01p_seq_euclidean
    {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    (u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
    (hu_mem : ∀ i n, DeGiorgi.MemW01p p (fun x => u n x i) Ω)
    (R : ι → ℝ)
    (hu_bdd_fun : ∀ i n, eLpNorm (fun x => u n x i) p (volume.restrict Ω) ≤ ENNReal.ofReal (R i))
    (hu_bdd_grad : ∀ i n, ∑ j : Fin d,
      eLpNorm (fun x => (Classical.choose (hu_mem i n).2).weakGrad x j)
        p (volume.restrict Ω) ≤ ENNReal.ofReal (R i)) :
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι), StrictMono φ ∧
      MemLp v p (volume.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (fun x => u (φ n) x - v x) p
        (volume.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨φ, w, hφ, hw, ht⟩ := rellich_kondrachov_W01p_seq_coordinates
    hΩ_open hΩ_bdd hp_one hp_top (fun i n x => u n x i) hu_mem R hu_bdd_fun hu_bdd_grad
  let v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι :=
    fun x => WithLp.toLp 2 (fun i => w i x)
  have : Fact (1 ≤ p) := ⟨hp_one⟩
  have h : TendstoInLp p (volume.restrict Ω) (u ∘ φ) v :=
    TendstoInLp.of_eval_piLp fun i =>
      tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨fun n => (hu_mem i (φ n)).1.1, hw i, ht i⟩
  exact ⟨φ, v, hφ, h.memLp, h.tendsto_eLpNorm⟩

end DifferentialGeometry.Analysis.Sobolev
