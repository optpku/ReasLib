/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.Normalization
import StacksCheckRecall

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S) [Scheme.Hom.FiniteType f] [IsSeparated f]

/- Lemma 37.43.1: a finite-type separated morphism is an isomorphism over an open
part of its relative normalization whose inverse image is exactly its quasi-finite locus. -/

end AlgebraicGeometry
