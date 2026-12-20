/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent

/-!
# Pullback of quasi-coherent modules on groupoid schemes

This module constructs pullback of equivariant quasi-coherent modules along a morphism of
groupoid schemes and records its object, action, and morphism formulas.
-/

@[expose] public section

open CategoryTheory Limits
open scoped CategoryTheory.Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

namespace QCoh

/-- A groupoid-scheme morphism respects source after passing to underlying schemes. -/
theorem map_s_left {S : Scheme.{u}} {G H : GroupoidScheme S} (f : Hom G H) :
    G.s.left ≫ f.obj.left = f.arrow.left ≫ H.s.left := by
  simpa using congrArg CategoryTheory.Over.Hom.left f.map_s

/-- A groupoid-scheme morphism respects target after passing to underlying schemes. -/
theorem map_t_left {S : Scheme.{u}} {G H : GroupoidScheme S} (f : Hom G H) :
    G.t.left ≫ f.obj.left = f.arrow.left ≫ H.t.left := by
  simpa using congrArg CategoryTheory.Over.Hom.left f.map_t

end QCoh

end AlgebraicGeometry.GroupoidScheme
