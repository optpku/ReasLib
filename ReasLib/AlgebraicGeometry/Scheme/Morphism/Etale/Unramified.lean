/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.LocalCriterion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat

/-!
# Étale and G-unramified morphisms

This file relates étaleness of scheme morphisms to flatness and G-unramifiedness,
both at a point and globally.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

namespace Scheme.Hom

variable {X S : Scheme.{u}}

end Scheme.Hom

namespace Etale

end Etale

end AlgebraicGeometry
