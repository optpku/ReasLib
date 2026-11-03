/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.ClosedImmersion

/-!
# Conormal sheaves under restriction to an open subscheme

A closed immersion into an open subscheme has the same conormal sheaf as its
composite with the open immersion.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Conormal

variable {Z U X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom.Conormal

