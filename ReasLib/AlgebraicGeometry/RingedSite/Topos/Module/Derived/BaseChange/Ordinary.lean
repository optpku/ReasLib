/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Adjunction
public import ReasLib.CategoryTheory.Adjunction.BaseChange

/-!
# Imports for ordinary base change on ringed topoi

This module re-exports the derived pullback and pushforward imports for sheaves
of modules on ringed topoi together with categorical base change for adjunctions.
These are the ingredients for comparing pullback after pushforward with
pushforward after pullback around a square of ringed topoi.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uX vX uX' vX' uS vS uS' vS' w

namespace RingedSite.ToposHom.DerivedBaseChange

variable [UnivLE.{max uX vX, w}] [UnivLE.{max uX' vX', w}]
  [UnivLE.{max uS vS, w}] [UnivLE.{max uS' vS', w}]

end RingedSite.ToposHom.DerivedBaseChange
