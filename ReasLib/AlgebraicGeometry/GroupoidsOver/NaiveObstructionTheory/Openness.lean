/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.NaiveObstructionTheory
public import ReasLib.AlgebraicGeometry.GroupoidsOver.OpennessOfVersality

/-! # Finite cohomology of naive obstruction theories and openness of versality -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor DerivedCategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {X : GroupoidsOver S} 

end AlgebraicGeometry.GroupoidsOver
