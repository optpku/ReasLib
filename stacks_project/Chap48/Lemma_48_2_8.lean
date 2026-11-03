/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.DualExt
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IsDualizingComplex

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
variable [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
variable (H : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
variable {ω : RingedSpace.ModuleDerived X.toRingedSpace}

variable (F : X.Modules) [hF : F.IsCoherent]

/- Lemma 48.2.8 -/

/- Lemma 48.2.8 (2) -/

/- Lemma 48.2.8 (3) -/

/- Lemma 48.2.8 (4) -/

/- Lemma 48.2.8 (5) -/

end AlgebraicGeometry.Scheme.IsDualizingComplex
