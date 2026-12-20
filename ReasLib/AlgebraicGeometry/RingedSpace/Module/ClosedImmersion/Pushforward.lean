/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.KernelAnnihilation
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.CategoryTheory.Sites.Topos.ClosedImmersion.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
public import ReasLib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Module pushforward along a closed immersion of ringed spaces

The main statements retain the minimal hypotheses: a closed embedding on underlying spaces and
local surjectivity of the structure-sheaf map.  Thin specializations to
`RingedSpace.IsClosedImmersion` are provided separately.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open scoped RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.ModulePushforward.ClosedImmersion

variable {X Z : RingedSpace.{u}} (i : Z ⟶ X)

end AlgebraicGeometry.RingedSpace.Hom.ModulePushforward.ClosedImmersion

namespace AlgebraicGeometry.RingedSpace.IsClosedImmersion

variable {X Z : RingedSpace.{u}} {i : Z ⟶ X}

/-- The full subcategory of `X.Modules` consisting of modules annihilated by the kernel of the
structure-sheaf map of `i`. -/
@[stacks 08KS "modules annihilated by the closed-immersion ideal"]
abbrev annihilated (i : Z ⟶ X) : ObjectProperty X.Modules :=
  fun G ↦ SheafOfModules.IsAnnihilatedByKernel
    (RingedSpace.Hom.toRingCatSheafHom i) G

/-- The category of module sheaves annihilated by the ideal of a closed immersion. -/
@[stacks 08KS "category of modules on a closed subspace"]
abbrev AnnihilatedModules (i : Z ⟶ X) := (annihilated i).FullSubcategory

namespace moduleEquivalence

end moduleEquivalence

end AlgebraicGeometry.RingedSpace.IsClosedImmersion
