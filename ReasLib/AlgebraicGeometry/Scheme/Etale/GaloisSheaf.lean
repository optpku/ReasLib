/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.StalkFunctor

/-!
# Stalk functor imports for Galois cohomology

This module re-exports the étale stalk functor module, which provides access to
the Galois module API used in the study of étale sheaves over a field.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Action.ModuleCat
open AlgebraicGeometry

noncomputable section

universe u

namespace GaloisCohomology

end GaloisCohomology

end
