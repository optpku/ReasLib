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

/- Proposition 30.15.3: for a Noetherian graded ring `A`, the quotient of finitely generated
graded `A`-modules by irrelevant modules is equivalent to coherent modules on `Proj 𝒜`. -/

