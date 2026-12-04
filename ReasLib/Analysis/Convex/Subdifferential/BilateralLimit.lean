/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.DirectionalClosure
public import ReasLib.Analysis.Calculus.ERealDirectionalDerivative

/-!
# Bilateral directional limits and empty subdifferentials

At a finite point of an extended-real convex function on a real coordinate
space, a right directional quotient limit gives the upper directional
derivative. The set of supporting slopes is empty exactly when some
direction has both its right and left directional difference quotients
tending to negative infinity.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 23 and 29.
-/

public section

open scoped Topology

namespace ERealConvex

variable {n : ℕ} {f : (Fin n → ℝ) → EReal} {x : Fin n → ℝ}

/-- At a finite point of a convex function, any right quotient limit is its
upper directional derivative. -/
theorem upperDirectionalDerivativeAt_eq_of_tendsto (hf : ConvexFunction f)
    (hx : f x ≠ ⊤ ∧ f x ≠ ⊥) {u : Fin n → ℝ} {L : EReal}
    (h : Filter.Tendsto (directionalDifferenceQuotientAt f x u) (𝓝[>] 0) (𝓝 L)) :
    upperDirectionalDerivativeAt f x u = L :=
  tendsto_nhds_unique
    (((convex_directionalDerivative_monotone_exists_and_sublinear f hf x hx).1 u).2.1) h

/-- At a finite point of a convex function the supporting slopes are absent exactly
when both directional quotient limits are negative infinity along one direction. -/
theorem not_nonempty_slopeSet_iff_exists_bilateralLimit_bot (hf : ConvexFunction f)
    (hx : f x ≠ ⊤ ∧ f x ≠ ⊥) :
    ¬ (subgradientInequalitySet f x).Nonempty ↔ ∃ u : Fin n → ℝ,
      Filter.Tendsto (directionalDifferenceQuotientAt f x u) (𝓝[>] 0) (𝓝 ⊥) ∧
      Filter.Tendsto (directionalDifferenceQuotientAt f x u) (𝓝[<] 0) (𝓝 ⊥) := by
  constructor
  · intro hempty
    obtain ⟨⟨u, hu, hneg⟩, _⟩ := (subdiff_or_directional_infinite f hf x hx).2 hempty
    have hdir := (convex_directionalDerivative_monotone_exists_and_sublinear f hf x hx).1
    refine ⟨u, by simpa [hu] using (hdir u).2.1, ?_⟩
    have htop := (hdir (-u)).2.1
    rw [hneg] at htop
    simpa using (bilateralDirectionalDerivative_iff_exists_neg_direction f x u hx).1 ⊤ htop
  · rintro ⟨u, hright, _⟩ ⟨g, hg⟩
    have hle := (subgradient_iff_le_directional f hf x hx g).1 hg u
    rw [upperDirectionalDerivativeAt_eq_of_tendsto hf hx hright] at hle
    exact (EReal.bot_lt_coe (g u)).not_ge hle

end ERealConvex
