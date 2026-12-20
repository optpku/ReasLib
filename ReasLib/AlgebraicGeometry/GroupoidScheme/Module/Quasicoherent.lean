/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback

/-!
# Quasi-coherent modules on groupoid schemes

This module defines equivariant quasi-coherent modules on a groupoid scheme, their
morphisms, and the resulting category.
-/

@[expose] public section

open CategoryTheory Limits
open scoped CategoryTheory.Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The first projection from the scheme of composable arrows. -/
def composableFst {S : Scheme.{u}} (G : GroupoidScheme S) :
    (pullback G.s G.t).left ⟶ G.R.left :=
  (pullback.fst G.s G.t).left

/-- The second projection from the scheme of composable arrows. -/
def composableSnd {S : Scheme.{u}} (G : GroupoidScheme S) :
    (pullback G.s G.t).left ⟶ G.R.left :=
  (pullback.snd G.s G.t).left

/-- The composition map on the underlying schemes. -/
def compositionMap {S : Scheme.{u}} (G : GroupoidScheme S) :
    (pullback G.s G.t).left ⟶ G.R.left :=
  G.c.left

namespace System

namespace Hom

end Hom

end System

namespace QCoh

end QCoh

end AlgebraicGeometry.GroupoidScheme
