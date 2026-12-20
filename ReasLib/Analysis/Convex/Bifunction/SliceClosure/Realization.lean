/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SliceClosure
public import ReasLib.Analysis.Convex.Bifunction.Closure
public import ReasLib.Analysis.Convex.Conjugate.Concave
public import ReasLib.Analysis.Convex.Conjugate.Coordinate

/-!
# Realization of pairs of partial closures

A closed convex bifunction without negative-infinite values realizes
a pair of saddle kernels when its sectionwise Fenchel conjugate gives
the lower kernel and concave biconjugation in the parameter gives the
upper kernel. This module states the unique-realization properties for
the two orders of partial closure, assuming the kernel avoids
negative infinity and the resulting lower representative is finite.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 34.
-/

@[expose] public section

namespace Bifunction

variable {m n : ℕ}

/-- The biconjugate in the parameter of the Fenchel pairing of a bifunction. -/
noncomputable def parameterBiconjugatePairing (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u : Fin m → ℝ) (p : Fin n → ℝ) : EReal :=
  ERealConvex.concaveConjugate
    (ERealConvex.concaveConjugate (fun v => ERealConvex.fenchelConjugate (F v) p)) u

/-- A closed convex bifunction, without bottom values, realizes the primal and adjoint
pairings of an ordered pair of saddle kernels. -/
def RealizesClosurePair (F L U : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  ClosedConvexBifunction F ∧ (∀ u x, F u x ≠ ⊥) ∧
    (∀ u p, L u p = ERealConvex.fenchelConjugate (F u) p) ∧
    ∀ u p, U u p = parameterBiconjugatePairing F u p

/-- Unique realization of both canonical closure pairs for concave-convex kernels,
under the finiteness hypotheses on their respective primal representatives. -/
structure HasCanonicalClosureRealizations (m n : ℕ) : Prop where
  upper : ∀ K : (Fin m → ℝ) → (Fin n → ℝ) → EReal, IsConcaveConvexOn Set.univ Set.univ K →
    (∀ u x, K u x ≠ ⊥) →
    let L := convexClosureInSecond (concaveClosureInFirst K)
    ((∀ u x, L u x ≠ ⊥) ∧ ∀ u x, L u x ≠ ⊤) →
      ∃! F, RealizesClosurePair F L (concaveClosureInFirst L)
  lower : ∀ K : (Fin m → ℝ) → (Fin n → ℝ) → EReal, IsConcaveConvexOn Set.univ Set.univ K →
    (∀ u x, K u x ≠ ⊥) →
    let U := concaveClosureInFirst (convexClosureInSecond K)
    let L := convexClosureInSecond U
    ((∀ u x, L u x ≠ ⊥) ∧ ∀ u x, L u x ≠ ⊤) →
      ∃! F, RealizesClosurePair F L U

end Bifunction
