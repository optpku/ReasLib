/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Continuity of real polynomials in several variables

A bivariate polynomial given by a finite rectangular sum of monomials is continuous
on the real plane. Substituting two continuous real-valued functions on a metric
space gives a continuous function there. More generally, a finite sum of coordinate
monomials indexed by multi-indices is continuous on positive-dimensional Euclidean space.
-/

/-- A finite rectangular sum of real bivariate monomials is continuous, as is its
composition with any pair of continuous real-valued maps from a metric space. -/
public theorem continuous_polynomial_two_variables
    (n m : ℕ) (c : ℕ → ℕ → ℝ) :
    let P : ℝ × ℝ → ℝ :=
        fun p =>
          Finset.sum (Finset.range (n + 1)) fun i =>
            Finset.sum (Finset.range (m + 1)) fun j =>
              c i j * (p.1 ^ i) * (p.2 ^ j)
    ;
    Continuous P ∧
      (∀ {X : Type*} [MetricSpace X] {f g : X → ℝ},
        Continuous f → Continuous g → Continuous (fun x => P (f x, g x))) := by
  dsimp only
  have hP : Continuous (fun p : ℝ × ℝ =>
      Finset.sum (Finset.range (n + 1)) fun i =>
        Finset.sum (Finset.range (m + 1)) fun j =>
          c i j * (p.1 ^ i) * (p.2 ^ j)) := by
    refine continuous_finsetSum (Finset.range (n + 1)) ?_
    intro i hi
    refine continuous_finsetSum (Finset.range (m + 1)) ?_
    intro j hj
    exact (continuous_const.mul (continuous_fst.pow i)).mul (continuous_snd.pow j)
  exact ⟨hP, fun hf hg => hP.comp₂ hf hg⟩

/-- A finite sum of real coordinate monomials with subtype-indexed coefficients is
continuous on Euclidean space. -/
public theorem continuous_polynomial_multi_index (k : ℕ) (hk : 1 ≤ k)
    (I : Finset (Fin k → ℕ)) (c : {i // i ∈ I} → ℝ) :
    let P : EuclideanSpace ℝ (Fin k) → ℝ :=
        fun x =>
          Finset.sum I.attach (fun i =>
            c i * Finset.prod Finset.univ (fun j => x j ^ (i.1 j)))
    ;
    Continuous P := by
  dsimp only
  refine continuous_finsetSum I.attach ?_
  intro i hi
  apply continuous_const.mul
  refine continuous_finsetProd Finset.univ ?_
  intro j hj
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin k) => x j) := by
    simpa using (PiLp.continuous_apply (p := 2) (β := fun _ : Fin k => ℝ) j)
  exact hcoord.pow (i.1 j)
