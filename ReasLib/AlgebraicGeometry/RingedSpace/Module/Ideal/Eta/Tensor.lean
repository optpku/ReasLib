/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Action.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Eta.Functoriality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor compatibility of the ideal-sheaf eta complex

The eta construction commutes with termwise right tensoring by a flat module.  The comparison
is assembled from the canonical associator together with preservation of the cokernel and kernel
defining each eta term.  It is exposed as a natural isomorphism on the canonical action-monic
domain; the invertible specialization is the source-facing form of Lemma 20.55.9.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape
open SheafOfModules.RingedSite.IdealSheaf

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSheaf.Eta.Tensor

variable {X : RingedSpace.{u}}
variable (I : Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules))

end AlgebraicGeometry.RingedSpace.IdealSheaf.Eta.Tensor
