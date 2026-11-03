/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Family
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits RingedSite.Localization

universe ι u v w z

variable  (X : S)

/- Remark 85.15.7 (Ringed variant over an object)
Apply family localization to the ringed slice over X. This is the iterated-slice
presentation of C/K, canonically equivalent to the family of slices over the
underlying component objects, not definitionally equal to that presentation. -/

section AmbientTopos

variable [UnivLE.{max ι u v, w}]

end AmbientTopos

section FamilyTopos

variable [UnivLE.{max ι u v, w}]

end FamilyTopos

section AmbientExtension

variable [UnivLE.{max ι v, z}]

section Coproduct

variable [UnivLE.{v, z}]

end Coproduct

end AmbientExtension

section FamilyExtension

variable [UnivLE.{max ι v, z}]

end FamilyExtension

