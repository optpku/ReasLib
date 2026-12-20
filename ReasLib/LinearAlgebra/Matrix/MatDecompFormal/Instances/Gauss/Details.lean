/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.DecompositionDriver
import ReasLib.LinearAlgebra.Matrix.RankNormalForm

/-!
# Gauss Rank Normal Form Details

Gauss rank normal-form predicates for the rectangular decomposition driver
and its positive-size subuniverse.
-/

universe u v

namespace MatDecompFormal.Instances

open MatDecompFormal.Framework

variable {R : Type v}

/-- Universe-level predicate used by the rectangular driver. -/
def GaussRank_P [Semiring R] (x : RectUniverse R) : Prop :=
  HasGaussRankNormalForm x.A

/-- Rank-normal-form attainability for a matrix in the positive rectangular universe. -/
def GaussRank_P_sub [Semiring R] (x_sub : PosRectUniverse R) : Prop :=
  GaussRank_P (x_sub : RectUniverse R)

/-- Coercion to the rectangular universe preserves the rank-normal-form predicate. -/
@[simp] theorem gaussRank_P_compat [Semiring R] (x_sub : PosRectUniverse R) :
    GaussRank_P_sub x_sub ↔ GaussRank_P (x_sub : RectUniverse R) :=
  Iff.rfl

end MatDecompFormal.Instances
