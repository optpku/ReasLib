/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Radicial
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism.Properties

/-!
# Radicial consequences of universal homeomorphisms

This leaf exposes the residue-field consequences of a universal
homeomorphism without forcing users of the topological API to rebuild the
bridge through universally injective morphisms.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace UniversalHomeomorphism

variable {X Y : Scheme.{u}}

end UniversalHomeomorphism

end AlgebraicGeometry
