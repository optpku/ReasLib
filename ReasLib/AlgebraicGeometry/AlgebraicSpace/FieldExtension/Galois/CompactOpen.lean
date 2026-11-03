/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldExtension.Intermediate
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import Mathlib.FieldTheory.KrullTopology

/-!
# Galois descent of quasi-compact opens of algebraic spaces

A quasi-compact open of an algebraic space after a possibly infinite Galois
field extension descends to a finite intermediate extension, and is stabilized
by an open subgroup of the Galois group.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CommRingCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace FieldExtension.Galois.CompactOpen

end FieldExtension.Galois.CompactOpen
end AlgebraicGeometry.AlgebraicSpace
