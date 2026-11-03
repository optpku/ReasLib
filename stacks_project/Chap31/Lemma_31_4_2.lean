/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.EmbeddedPoints.GenericPoints
import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Support
import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Quasicoherent
import ReasLib.AlgebraicGeometry.Scheme.Module.EmbeddedPoints.Support

open AlgebraicGeometry

universe u

section Module

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
variable (ℱ : X.Modules) [ℱ.IsCoherent]

/- Lemma 31.4.2 (1): the points minimal under specialization in the support of a coherent module
on a locally Noetherian scheme are associated points of the module. -/

/- Lemma 31.4.2 (2): an associated point of a coherent module on a locally Noetherian scheme is
embedded exactly when it is not minimal under specialization in the support of the module. -/

end Module

section Scheme

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

/- Lemma 31.4.2 (3): an embedded point of a locally Noetherian scheme is an associated point
that is not a generic point of an irreducible component. -/

end Scheme
