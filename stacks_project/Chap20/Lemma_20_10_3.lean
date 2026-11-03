/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Augmentation
import StacksCheckRecall

@[expose] public section

/- Lemma 20.10.3 (Tag 01EL): for a ringed site, the free Čech chain complex represents the
cochain complex obtained by evaluating a presheaf module on the Čech intersections.  The
ringed-space open-cover case is the specialization of these generic owners; no second
chapter-local comparison object is needed. -/

open AlgebraicGeometry.RingedSpace.ModuleCech

open SheafOfModules.RingedSite.Cech

end
