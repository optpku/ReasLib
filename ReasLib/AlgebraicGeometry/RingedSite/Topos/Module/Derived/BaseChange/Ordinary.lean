/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Adjunction
public import ReasLib.CategoryTheory.Adjunction.BaseChange

@[expose] public section

open CategoryTheory

noncomputable section

universe uX vX uX' vX' uS vS uS' vS' w

namespace RingedSite.ToposHom.DerivedBaseChange

variable [UnivLE.{max uX vX, w}] [UnivLE.{max uX' vX', w}]
  [UnivLE.{max uS vS, w}] [UnivLE.{max uS' vS', w}]

end RingedSite.ToposHom.DerivedBaseChange
