/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Specialization.GeometricPoint
import ReasLib.CategoryTheory.Functor.KanExtension.UniverseCertificates
import StacksCheckRecall

open CategoryTheory Opposite
open AlgebraicGeometry Scheme

universe u

@[expose] public section

noncomputable section

attribute [local instance] Functor.UniverseKan.typeLeft

variable [∀ X : Scheme.{u}, HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable {S : Scheme.{u}} (s t : GeometricPoint S)

variable (F : Sheaf S.smallEtaleTopology (Type (u + 1)))

/- Remark 59.75.1 (Alternative description of sp) (1): genuine inverse-image
sections on the pointed strict henselization are identified with the stalk at `s`
by the canonical closed-point germ transformation. -/

/- Remark 59.75.1 (Alternative description of sp) (2): germs identify sections
of the twice-pulled-back sheaf at the geometric lift with the original stalk at `t`. -/

/- Remark 59.75.1 (Alternative description of sp) (3): independently constructed
stalk specialization is pullback of sections along the geometric lift, under the
two canonical identifications. -/

end
