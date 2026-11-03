/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.SerreQuotient
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/- Proposition 30.14.4: when `A` is finite type over its Noetherian degree-zero part and
generated in degree one, the quotient of finite graded modules by torsion modules is equivalent
to coherent modules on `Proj 𝒜`. -/

