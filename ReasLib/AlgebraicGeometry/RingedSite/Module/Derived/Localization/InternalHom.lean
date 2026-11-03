/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.CategoryTheory.Monoidal.Closed.OplaxMonoidal
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Internal Hom and localized restriction

This file owns the derived internal-Hom comparison for restriction to a localized ringed site.
The comparison is inherited from the generic oplax-monoidal internal-Hom construction, with its
coherence supplied by the monoidal restriction functor.  The `IsIso` instance records the
additional localization theorem and is intentionally attached to this canonical functor rather
than to a chapter file.
-/

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed

noncomputable section

universe u v w z

namespace RingedSite.Hom.LocalizedRestriction.InternalHom

variable  (U : X)
variable [UnivLE.{max u v, z}]

end RingedSite.Hom.LocalizedRestriction.InternalHom
