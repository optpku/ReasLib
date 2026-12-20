/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pushforward.Composition
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.AlgebraicGeometry.RingedSpace.Morphism.Thickening

/-!
# First-order thickenings of ringed spaces

A first-order thickening is a thickening of ringed spaces whose kernel ideal sheaf is square
zero. A morphism of thickenings of a fixed ringed space induces a map of kernel ideals.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

open Hom

/-- A first-order thickening of ringed spaces is a thickening whose kernel ideal sheaf has
square zero. -/
class IsFirstOrderThickening {X X' : RingedSpace.{u}} (i : X ⟶ X') : Prop
    extends IsThickening i where
  /-- The kernel of `i^♯` has square zero. -/
  square_zero :
    SheafOfModules.RingedSite.KernelIdeal.IsSquareZero (Hom.commRingSheafPushforwardMap i)

/-- The underlying map of a first-order thickening is an isomorphism of topological spaces. -/
instance instIsIso_base {X X' : RingedSpace.{u}} {i : X ⟶ X'}
    [h : IsFirstOrderThickening i] : IsIso i.hom.base :=
  h.base_isIso

namespace Hom

/-- The kernel ideal of a first-order thickening, viewed as an `𝒪_X`-module by inverse image. -/
noncomputable abbrev idealModule {X X' : RingedSpace.{u}} (i : X ⟶ X') : X.Modules :=
  (i ^*).obj (kernelIdealSheaf i)

end Hom

end AlgebraicGeometry.RingedSpace
