/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
public import ReasLib.AlgebraicGeometry.Scheme.Module.GradedSections.Associated

/-!
# Multiplication of associated twisted-section sheaves

The canonical multiplication from an associated twisted-section sheaf tensored with the
associated twist is specified by multiplication of homogeneous fractions on projective
standard opens.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.GradedSections

variable {X : Scheme.{u}}
variable (L : X.Modules)  (F : X.Modules)

namespace AssociatedTwistedMultiplication

end AssociatedTwistedMultiplication

end AlgebraicGeometry.Scheme.Modules.GradedSections
