/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupScheme.Action.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Action.Morphism
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent.Pullback

/-!
# Pullback of equivariant quasi-coherent modules

This module specializes pullback along a morphism of groupoid schemes to an equivariant
morphism between schemes carrying an action of a fixed group scheme.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh.Equivariant

/-- The underlying scheme morphism `1_G × f` induced by an equivariant morphism `f`. -/
def oneProd {S : Scheme.{u}} (G : Grp (Over S)) {X Y : GroupScheme.Action G}
    (f : Y ⟶ X) : (G.X ⊗ Y.X).left ⟶ (G.X ⊗ X.X).left :=
  (GroupoidScheme.ofActionArrow G f).left

end AlgebraicGeometry.Scheme.QCoh.Equivariant
