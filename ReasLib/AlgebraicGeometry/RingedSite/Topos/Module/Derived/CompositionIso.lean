/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Pullback.RingModel

/-! # Composition isomorphisms for derived module pullback -/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Functor
open CategoryTheory.SimplicialSites

noncomputable section

universe u v w uC vC uD vD uH vH

namespace RingedSite.ToposHom.DerivedPullbackComposition

private def totalModel {C : Type uC} {D : Type uD} {H : Type uH}
    [Category.{vC} C] [Category.{vD} D] [Category.{vH} H]
    (F : C ⥤ H) (L : C ⥤ D) (W : MorphismProperty C)
    [L.IsLocalization W] [F.HasLeftDerivedFunctor W] : LeftDerived.Model F L W :=
  ⟨F.totalLeftDerived L W, F.totalLeftDerivedCounit L W, inferInstance⟩

variable [UnivLE.{max u v, w}]

end RingedSite.ToposHom.DerivedPullbackComposition
