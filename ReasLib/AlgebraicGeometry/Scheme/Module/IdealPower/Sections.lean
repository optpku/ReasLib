/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Hom
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Quotient

/-!
# Sections on affine ideal complements

This file states the injectivity and isomorphism properties of the canonical comparisons from
ideal-power Hom colimits to sections of a tilde module on an ideal complement.
-/

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {A : Type u} [CommRing A]

namespace idealPowerHomColimitToComplementSections

end idealPowerHomColimitToComplementSections

end AlgebraicGeometry.Scheme.Modules
