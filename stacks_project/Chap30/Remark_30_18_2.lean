/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.Chow.Density
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Chow.Projective
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

/- Remark 30.18.2 (1): the morphism of a Chow modification is H-projective. -/

/- Remark 30.18.2 (2): a Chow modification can be chosen so that the preimage of its
distinguished open is scheme-theoretically dense. -/

/- Remark 30.18.2 (3): when the original scheme is reduced, the modification can also be chosen
with reduced source while retaining the dense-preimage property. -/

