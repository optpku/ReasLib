/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import ReasLib.Algebra.Category.Ring.Sheaf.LocallyRinged.Point
public import ReasLib.AlgebraicGeometry.RingedSite.LocalHom
public import ReasLib.AlgebraicGeometry.RingedSite.Stalk
import Mathlib.Tactic.CrossRefAttribute

/-!
# Point criteria for local morphisms of commutative ringed sites

The canonical map on stalk rings is owned by the bundled ringed-site morphism.  Locality can be
tested on these maps when the source site has enough points, or on any conservative family of
points.  This keeps point transport and the inverse-image comparison out of downstream APIs.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace RingedSite.Hom

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [JD.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {𝒪C : Sheaf JC CommRingCat.{max u v}}
variable {𝒪D : Sheaf JD CommRingCat.{max u v}}

end RingedSite.Hom
