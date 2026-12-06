/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Embedding
public import ReasLib.Analysis.Distribution.BoundedVariation.Complete
public import ReasLib.Analysis.Distribution.BoundedVariation.Seminorm

/-!
# Embeddings for Vogel's Theorem 8.16

The canonical BV-to-Lᵖ map preserves the almost-everywhere class of the L¹
representative. The images in parts (1), (2), and (3) use the strong subcritical,
critical weak, and one-dimensional weak-* topologies, respectively.
-/

namespace VariationalRegularization

open BVCompactness

/- vogel | Chap08.Theorem_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_16.Embedding
Canonical BV-to-Lᵖ embedding up to the critical exponent in positive dimension.
-/
#check (@_root_.VariationalRegularization.BVCompactness.toLp :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp : p ≤ criticalExponent d),
    BV Ω → MeasureTheory.Lp ℝ p (domainMeasure Ω))

#check (@_root_.VariationalRegularization.BVCompactness.subcriticalLpImage :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp : p < criticalExponent d)
    (S : Set (BV Ω)),
    Set (MeasureTheory.Lp ℝ p (domainMeasure Ω)))

#check (@_root_.VariationalRegularization.BVCompactness.criticalWeakImage :
  ∀ {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (h1d : 1 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (S : Set (BV Ω)),
    Set (WeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d))))

#check (@_root_.VariationalRegularization.BVCompactness.endpointWeakStarImage :
  ∀ {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    [HasBoundedBVExtension Ω]
    (S : Set (BV Ω)),
    Set (WeakDual ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))))

end VariationalRegularization
