/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Annihilator
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Annihilator
import StacksCheckRecall

@[expose] public section

/- Definition 17.23.1 (0H2H): the annihilator of `F` is the kernel subobject of the canonical
action map from the structure module to the internal endomorphism sheaf of `F`. -/

/- The underlying module sheaf, canonical action map, inclusion, and kernel equation are reusable
named views of the subobject owner. -/

/- The point-free kernel owner is defined for arbitrary commutative ringed sites; the
ringed-space declarations above are only the source-facing specialization. -/

/- The image of an annihilator section is a structure-sheaf section acting trivially on `F`. -/

