/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification
public import ReasLib.AlgebraicGeometry.Scheme.Regular

/-!
# Resolutions of singularities

For a Noetherian integral scheme, a resolution of singularities is a proper
birational morphism from a regular integral scheme. The class `IsResolution`
packages this as a modification together with regularity of the source and
provides that regularity as an instance.
-/

@[expose] public section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} [IsNoetherian Y] [IsIntegral Y]

/-- Over a Noetherian integral target, a resolution of singularities is a modification with
regular source. -/
class IsResolution (f : X ⟶ Y) [IsNoetherian Y] [IsIntegral Y] : Prop
    extends IsModification f where
  /-- The source of a resolution of singularities is regular. -/
  regularSource : Scheme.Regular X

attribute [instance] IsResolution.regularSource

namespace IsResolution

end IsResolution

end AlgebraicGeometry
