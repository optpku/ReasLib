/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Abelian

/-! # Homology of quasi-coherent complexes on associated sites -/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits GroupoidsOver

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.QCoh

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver.QCoh
