/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.UniverseLift
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous

/-!
# Big Zariski sites and ringed topoi

This module re-exports the sheaf functors on the big Zariski sites of schemes
and the conservative universe lifts for module sheaves on standard scheme
sites. It also exposes the ringed-site morphism API and the construction of
morphisms of topoi from cocontinuous functors.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Zariski.Big

variable {T S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Zariski.Big
