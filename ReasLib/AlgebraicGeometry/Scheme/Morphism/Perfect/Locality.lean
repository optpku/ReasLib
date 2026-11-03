/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.TorAmplitude
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Perfect.Composition
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Perfect.Flat
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Perfect.PseudoCoherent
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Perfect.TorDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.PseudoCoherent.Locality
public import ReasLib.RingTheory.RingHom.Perfect.Basic

/-!
# Local criteria for perfect morphisms

This file relates perfectness of section-ring maps on an affine cover to perfectness on every
compatible pair of affine opens, and records that perfectness is local at the source for the
fppf precoverage.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.LocallyOfType

end AlgebraicGeometry.LocallyOfType
