/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {S X : Scheme.{u}} [IsNoetherian S]
variable (f : X ⟶ S) [FiniteType f]
variable [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
variable (HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace))
variable [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
variable (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
variable (ωS : RingedSpace.ModuleDerived S.toRingedSpace) 
variable (cover : FiniteSeparatedOpenCover f) 

/- Definition 48.20.5: the complex obtained by the finite-cover construction is the dualizing
complex on `X` normalized relative to `ωS`. -/

end AlgebraicGeometry.Scheme.Hom
