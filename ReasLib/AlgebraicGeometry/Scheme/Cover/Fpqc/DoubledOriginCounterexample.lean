/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong.PuncturedAffineSpace
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc.Coproduct

/-!
# The doubled-origin fpqc counterexample

This module constructs the singleton coproduct family over countably infinite affine space with
its origin doubled and records its local neighborhood behavior and failure to be an fpqc covering.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedAffineSpace.DoubleAlong.FpqcCounterexample

variable (k : Type u) [Field k]

end AlgebraicGeometry.PuncturedAffineSpace.DoubleAlong.FpqcCounterexample
