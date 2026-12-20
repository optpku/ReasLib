/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Topology.Semicontinuity.EReal
public import ReasLib.Analysis.Convex.StrongDualSubdifferential

/-!
# Assumptions for incremental projected subgradient methods

The data consist of finitely many proper, lower semicontinuous, convex
extended-real component objectives on a real normed space. A single positive
constant `L` bounds the norm of every continuous-dual subgradient of every
component at each point of the feasible set. The common bound can be
retrieved with `IncrementalProjectedSubgradientAssumptions.bound`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite family of extended-real-valued functions on a real normed space, together with a
positive common bound `L` such that each component is proper, lower semicontinuous, and convex,
and every continuous-dual subgradient at a point of `C` has norm at most `L`. -/
structure IncrementalProjectedSubgradientAssumptions {m : ℕ}
    (f : Fin m → E → EReal) (C : Set E) where
  L : ℝ
  L_pos : 0 < L
  proper (i : Fin m) : IsProperExtendedRealFunction (f i)
  closed (i : Fin m) : LowerSemicontinuous (f i)
  convex (i : Fin m) : is_convex_function (f i)
  norm_le {i : Fin m} {x : E} {g : StrongDual ℝ E}
      (hx : x ∈ C) (hg : g ∈ strongDualSubdifferential (f i) x) : ‖g‖ ≤ L

/-- The common bound constant carried by an incremental projected subgradient assumption
package. -/
def IncrementalProjectedSubgradientAssumptions.bound {m : ℕ} {f : Fin m → E → EReal} {C : Set E}
    (h : IncrementalProjectedSubgradientAssumptions f C) : ℝ :=
  h.L
