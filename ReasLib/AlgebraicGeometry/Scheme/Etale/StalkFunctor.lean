/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.GaloisModule

/-!
# Additive étale stalks over a field

This module re-exports the geometric stalk construction for sheaves of abelian
groups on the small étale site of a field. A chosen separable closure defines
the site point, and its Galois automorphisms act on the resulting stalk by
additive automorphisms.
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
