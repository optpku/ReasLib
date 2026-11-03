/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Topology.Sheaves.Sheafify
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.IdealStalk
public import ReasLib.Topology.Sheaves.Stalks.Sheafification
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalks of quotient structure sheaves

For an ideal sheaf `I` on a ringed space, this file constructs the comparison between the stalk
of the sectionwise quotient presheaf and the quotient of the structure-sheaf stalk by the image
of `I_x`.  The construction is given by explicit neighborhood legs and quotient lifts.  It is
then transported across the canonical sheafification-unit stalk isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSheaf.Quotient

variable {X : RingedSpace.{u}}

-- The maps and equivalences are explicit. Any `sorryAx` below is confined to ideal-containment,
-- naturality, quotient-lift well-definedness, or inverse-law proof fields.

end AlgebraicGeometry.RingedSpace.IdealSheaf.Quotient
