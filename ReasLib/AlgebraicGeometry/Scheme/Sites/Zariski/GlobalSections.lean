/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.StandardSmall
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.Algebra.Category.CommRingCat.Colimits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.PullbackSections
public import ReasLib.Algebra.Category.CommRingCat.ULift
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import ReasLib.Algebra.Category.Ring.Limits

/-!
# The terminal object of the small Zariski site

The identity open immersion of a scheme is terminal in its small Zariski site.
This module constructs the terminal object by reflecting terminality from the
slice category of schemes over the base. Evaluation at this object gives global
sections on the small Zariski site.
-/

@[expose] public section

set_option backward.privateInPublic true

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Zariski.Small

/-- The identity open immersion, as an object of the small Zariski site. -/
private def terminalOpen (S : Scheme.{u}) : S.smallZariskiSite :=
  MorphismProperty.Over.mk _ (𝟙 S) inferInstance

/-- The identity open immersion is terminal in the small Zariski site. -/
private def terminalOpenIsTerminal (S : Scheme.{u}) : IsTerminal (terminalOpen S) :=
  isLimitOfReflects (MorphismProperty.Over.forget @IsOpenImmersion ⊤ S)
    ((isLimitMapConeEmptyConeEquiv
      (MorphismProperty.Over.forget @IsOpenImmersion ⊤ S) (terminalOpen S)).symm Over.mkIdTerminal)

end AlgebraicGeometry.Scheme.Zariski.Small
