/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Gauss.Details
import ReasLib.LinearAlgebra.Matrix.SmithNormalForm.Rectangular

/-!
# Smith normal form for rectangular descent

The predicates lift matrix-level Smith attainability to the rectangular
descent universe and its positive subuniverse.
-/

universe v

namespace MatDecompFormal.Instances

open MatDecompFormal.Framework

variable {R : Type v}

/-- The rectangular driver predicate asserts that the matrix admits Smith normal form. -/
def Smith_P [Semiring R] (x : RectUniverse R) : Prop :=
  HasSmithNormalForm x.A

/-- Attainability of Smith normal form on the positive rectangular universe. -/
def Smith_P_sub [Semiring R] (x_sub : PosRectUniverse R) : Prop :=
  Smith_P (x_sub : RectUniverse R)

/-- The positive-universe predicate agrees with the rectangular predicate after coercion. -/
@[simp] theorem smith_P_compat [Semiring R] (x_sub : PosRectUniverse R) :
    Smith_P_sub x_sub ↔ Smith_P (x_sub : RectUniverse R) :=
  Iff.rfl

end MatDecompFormal.Instances
