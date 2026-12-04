/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.RiemannRoch
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Imports for Clifford theory on curves

This module brings together the APIs for curves over a field, geometric irreducibility,
smoothness, and properness of projective morphisms. It also re-exports the imports of
the Riemann–Roch module.
-/

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.Scheme Scheme.Hom Scheme.Modules

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
