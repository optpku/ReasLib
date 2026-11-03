/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.RelativeLeray
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.BoundedBelow
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative Leray spectral sequences on ringed spaces

The data owners in this leaf are definitional specializations of
`RingedSite.Hom.RelativeLeray` to opens ringed sites.  The companion propositions compare their
generic targets with the ordinary ringed-space higher-direct-image notation; no second realization
or map structure is introduced.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleRelativeLeray

variable {X Y Z : RingedSpace.{u}}

/-- The textbook ordinary page-two target `R^p g_* (R^q f_* F)`. -/
@[stacks 01F6 "higher-direct-image relative Leray page two"]
abbrev higherDirectImagePageTwo (f : X ⟶ Y) (g : Y ⟶ Z) (F : X.Modules)
    (p q : ℕ) : Z.Modules :=
  higherDirectImageModule g (higherDirectImageModule f F q) p

/-- The textbook ordinary abutment `R^n (g ∘ f)_* F`. -/
@[stacks 01F6 "higher-direct-image relative Leray abutment"]
abbrev higherDirectImageAbutment (f : X ⟶ Y) (g : Y ⟶ Z) (F : X.Modules)
    (n : ℕ) : Z.Modules :=
  higherDirectImageModule (f ≫ g) F n

namespace BoundedBelow

end BoundedBelow

end AlgebraicGeometry.RingedSpace.ModuleRelativeLeray
