/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.OpenRestriction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Open immersions of locally ringed spaces

The canonical mathlib predicate remains the owner.  This file provides its
stalkwise criterion and the universal interface for the image-open
restriction.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology TopologicalSpace

universe u

namespace AlgebraicGeometry.LocallyRingedSpace

namespace Hom

variable {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) [H : IsOpenImmersion f]

/-- The image of an open immersion as an open subset of its target. -/
@[stacks 01HE "image open of an open immersion"]
def opensRange : Opens Y :=
  ⟨Set.range f.base, H.base_open.isOpen_range⟩

end Hom

namespace IsOpenImmersion

variable {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) [H : IsOpenImmersion f]

/-- The canonical inverse of a surjective open immersion, obtained from the universal property
of open immersions. -/
@[stacks 01HH "inverse of a surjective open immersion"]
noncomputable def inverseOfSurjective (hf : Function.Surjective f.base) : Y ⟶ X :=
  lift f (𝟙 Y) (fun y _ ↦ hf y)

end IsOpenImmersion

end AlgebraicGeometry.LocallyRingedSpace
