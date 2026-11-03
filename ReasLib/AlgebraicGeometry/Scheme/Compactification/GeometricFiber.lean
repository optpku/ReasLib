/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Fiber

/-!
# Compactifications of geometric fibres
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Compactification

open AlgebraicGeometry.Scheme.Etale.etaleDerivedLowerShriek

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (ybar : GeometricPoint Y)
variable (P : Of Y (Over.mk f))

end AlgebraicGeometry.Scheme.Compactification

end
