/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-separatedness of a doubled-open gluing
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.DoubleAlong

variable {X : Scheme.{u}} (U : X.Opens)

end AlgebraicGeometry.Scheme.DoubleAlong
