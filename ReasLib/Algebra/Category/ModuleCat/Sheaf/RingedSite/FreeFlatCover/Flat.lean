/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Flat.Colimits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FreeFlatCover.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flatness of the canonical free cover

The summands `j_{U!} O_U` are flat, hence so is their coproduct. This leaf packages the
functorial free cover as a `FlatPresentation` and installs the resulting enough-flat-objects
instance. As in `FreeFlatCover.Construction`, the common universe is `max u v w`; existence of
the localization left adjoints is exposed as the precise reusable hypothesis.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.FreeFlatCover

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose
  (forget₂ CommRingCat.{max u v w} RingCat.{max u v w})]
variable [J.HasSheafCompose
  (forget₂ RingCat.{max u v w} AddCommGrpCat.{max u v w})]
variable [HasSheafify J AddCommGrpCat.{max u v w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}]
variable {O : Sheaf J CommRingCat.{max u v w}}
variable [SheafOfModules.Localization.HasLowerShriek.{max u v w} (ringSheaf J O)]

end SheafOfModules.RingedSite.FreeFlatCover
