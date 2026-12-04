/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import Mathlib.LinearAlgebra.Matrix.Dual
public import ReasLib.Analysis.Convex.Subdifferential.Inequality

/-!
# Images of subdifferentials

The image of a set under the subdifferential is the union of the subgradient sets
at its points. In finite real coordinate spaces, the dot product identifies the
linear functionals in these sets with vectors. The image is the projection onto
the second coordinate of the subgradient graph restricted to the given set.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*.
-/

@[expose] public section

/-- The union of the Euclidean subgradient sets over the points of a set. -/
def subdifferentialImageOn {n : ℕ} (f : (Fin n → ℝ) → EReal) (S : Set (Fin n → ℝ)) :
    Set (Fin n → ℝ) :=
  ⋃ x ∈ S, ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x)

/-- Projecting the subgradient graph over a set onto its second coordinates yields its image. -/
lemma snd_image_subdifferentialGraphOn
    {n : ℕ} {f : (Fin n → ℝ) → EReal} {S : Set (Fin n → ℝ)} :
    Prod.snd ''
        {p : (Fin n → ℝ) × (Fin n → ℝ) |
          p.1 ∈ S ∧
            p.2 ∈ ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f p.1)} =
      subdifferentialImageOn f S := by
  ext xStar
  constructor
  · intro hxStar
    -- Unpack a graph point and read off its second coordinate as an element of the union.
    rcases hxStar with ⟨p, hp, rfl⟩
    exact Set.mem_iUnion.2 ⟨p.1, Set.mem_iUnion.2 ⟨hp.1, hp.2⟩⟩
  · intro hxStar
    -- Conversely, every element of the union comes from the graph point `(x, xStar)`.
    simp only [subdifferentialImageOn, Set.mem_iUnion] at hxStar
    rcases hxStar with ⟨x, hxS, hxSub⟩
    exact ⟨(x, xStar), ⟨hxS, hxSub⟩, rfl⟩
