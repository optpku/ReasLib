/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.LocalizedChern.Mixed

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.LocalizedChern

universe u

/- Remark 42.52.3: In Situation 42.50.1, the mixed series
c⁽ᵖ⁾(Z ⟶ X, E) = 1 + c₁(E) + ⋯ + c_{p-1}(E) + c_p(Z ⟶ X, E) + c_{p+1}(Z ⟶ X, E) + ⋯
is the cutoff-valued family in A⁽ᵖ⁾(Z ⟶ X) with ambient Chern classes of E in
degrees n < p and localized Chern classes along Z ⟶ X in degrees n ≥ p. -/

