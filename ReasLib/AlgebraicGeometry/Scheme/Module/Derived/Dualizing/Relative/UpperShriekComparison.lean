/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Pseudofunctor
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NewUpperShriek.Dualizing

/-!
# Exceptional inverse image and relative dualizing sheaves

This module brings together the compactification-based exceptional inverse
image pseudofunctor and the exceptional inverse image imports using dualizing
complexes. It also re-exports the relative dualizing sheaf framework, including
restriction maps for sections on nested affine opens.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.UpperShriekAssignment

variable {S : Scheme.{u}} [IsNoetherian S]

end AlgebraicGeometry.Scheme.UpperShriekAssignment

namespace AlgebraicGeometry.Scheme.NewUpperShriekAssignment

variable {S : Scheme.{u}} [IsNoetherian S]
variable [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
variable {H : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace)}
variable {omegaS : RingedSpace.ModuleDerived S.toRingedSpace}

end AlgebraicGeometry.Scheme.NewUpperShriekAssignment
