/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.StructureSheaf
public import ReasLib.CategoryTheory.Adjunction.LeftExact.Localization
public import ReasLib.CategoryTheory.Limits.OverPost
import Mathlib.Tactic.CrossRefAttribute

/-!
# Localization of morphisms between site-presented ringed topoi

This module specializes slice localization of a left-exact adjunction to the underlying sheaves of
the structure sheaves of a ringed-site morphism.  The underlying categorical base change remains
owned by `LeftExactAdjunction.Localization`; only the ringed specialization lives here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MorphismOfTopoiIn

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Hom

variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vX, w}]

section DirectImage

end DirectImage

section InverseImage

end InverseImage

end RingedSite.Hom
