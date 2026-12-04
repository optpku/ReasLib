/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.AssociatedStructureSheaf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.StructureSheaf

/-!
# Ringed sites of categories fibred in groupoids

This module re-exports ringed sites and their morphisms, together with the
structure sheaf constructions for categories fibred in groupoids over schemes.
Over the big fppf site of a scheme, the inherited structure sheaf is obtained
by precomposing the base structure sheaf with the projection.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
universe u
namespace AlgebraicGeometry.GroupoidsOver
variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver
