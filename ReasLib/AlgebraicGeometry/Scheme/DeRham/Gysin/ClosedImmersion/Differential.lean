/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.Differential

/-!
# Differential compatibility imports for closed-immersion Gysin maps

This module brings together the exterior-power realization of relative forms for
closed immersions and the differential-compatibility imports for Gysin morphisms
given by equations. The latter include restriction of the base coefficient sheaf
to the common zero locus of those equations.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Hom
  Scheme.Hom.LocalCohomology

universe u

namespace AlgebraicGeometry
namespace Scheme.DeRham.Gysin

variable {Z X S : Scheme.{u}}

end Scheme.DeRham.Gysin
end AlgebraicGeometry

end
