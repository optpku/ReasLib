/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham
public import ReasLib.Topology.Sheaves.Ring.Definition
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Homology.Additive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Direct-image comparison for relative de Rham complexes

For a continuous map `f : X ⟶ Y`, relative forms of the direct-image ring sheaves map
canonically to the direct image of the relative form sheaves.  The construction is induced by the
identity map on every section module and the module-sheafification adjunction.
-/

@[expose] public section

open CategoryTheory ComplexShape TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace TopCat.Sheaf.DeRham.DirectImage

variable {X Y : TopCat.{u}} (f : X ⟶ Y)
variable {O₁ O₂ : X.Sheaf CommRingCat.{u}}

/-- Direct image of a commutative ring sheaf. -/
abbrev ring (O : X.Sheaf CommRingCat.{u}) : Y.Sheaf CommRingCat.{u} :=
  (TopCat.Sheaf.pushforward CommRingCat.{u} f).obj O

/-- Direct image of a morphism of commutative ring sheaves. -/
abbrev ringMap (φ : O₁ ⟶ O₂) : ring f O₁ ⟶ ring f O₂ :=
  (TopCat.Sheaf.pushforward CommRingCat.{u} f).map φ

/-- The underlying ring-sheaf map identifying the ring sheaf of a direct image with the direct
image of the underlying ring sheaf. -/
abbrev structureMap (O : X.Sheaf CommRingCat.{u}) :=
  TopCat.Sheaf.commRingSheafPushforwardId f O

/-- Direct image of module sheaves along the canonical underlying-ring comparison. -/
abbrev modules (O : X.Sheaf CommRingCat.{u}) :=
  SheafOfModules.pushforward (structureMap f O)

variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat]

variable [HasWeakSheafify (Opens.grothendieckTopology Y) AddCommGrpCat]
variable [(Opens.grothendieckTopology Y).WEqualsLocallyBijective AddCommGrpCat]

end TopCat.Sheaf.DeRham.DirectImage
