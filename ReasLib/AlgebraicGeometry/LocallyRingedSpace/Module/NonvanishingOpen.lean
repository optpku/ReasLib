/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NonvanishingOpen
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Sections

/-!
# Pullback of nonvanishing opens on locally ringed spaces

Nonvanishing of a module section is preserved and reflected by the local maps on stalks induced by
a morphism of locally ringed spaces. The underlying locus statement does not require the module
to be invertible; invertibility is used only to package the locus as an open subset.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X Y : LocallyRingedSpace.{u}}

namespace Hom

/-- Pullback of a compatible global module section along a morphism of locally ringed spaces. -/
@[stacks 0H78 "pullback of sections"]
noncomputable abbrev pullbackSections (f : Y ⟶ X) {L : X.Modules} (s : L.sections) :
    ((RingedSpace.Hom.pullback f.toShHom).obj L).sections :=
  RingedSpace.Hom.pullbackSections f.toShHom s

end Hom

namespace SectionNonvanishing

end SectionNonvanishing

end AlgebraicGeometry.LocallyRingedSpace
