/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quasicoherent

/-!
# Pullback of quasi-coherent modules on groupoids in algebraic spaces

This module constructs pullback of equivariant quasi-coherent modules along a morphism of
groupoids in algebraic spaces and records its object, action, and morphism formulas.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

namespace QCoh

/-- A groupoid morphism respects source after passing to underlying algebraic spaces. -/
def map_s_left {S : Scheme.{u}} {B : AlgebraicSpace S} {G H : GroupoidAlgebraicSpace B}
    (f : Hom G H) : G.s.left ≫ f.obj.left = f.arrow.left ≫ H.s.left :=
  (Over.comp_left G.R G.U H.U G.s f.obj).symm.trans
    ((congrArg (fun k : G.R ⟶ H.U ↦ k.left) f.map_s).trans (Over.comp_left G.R H.R H.U f.arrow H.s))

/-- A groupoid morphism respects target after passing to underlying algebraic spaces. -/
def map_t_left {S : Scheme.{u}} {B : AlgebraicSpace S} {G H : GroupoidAlgebraicSpace B}
    (f : Hom G H) : G.t.left ≫ f.obj.left = f.arrow.left ≫ H.t.left :=
  (Over.comp_left G.R G.U H.U G.t f.obj).symm.trans
    ((congrArg (fun k : G.R ⟶ H.U ↦ k.left) f.map_t).trans (Over.comp_left G.R H.R H.U f.arrow H.t))

end QCoh

end AlgebraicGeometry.GroupoidAlgebraicSpace
