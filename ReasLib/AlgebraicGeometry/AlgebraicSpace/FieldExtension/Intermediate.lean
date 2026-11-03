/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldExtension.Galois
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Support

/-!
# Intermediate projections of field-extension base changes

An intermediate field `K'` of a field extension `kbar / k` induces a projection
of fibre-product base changes `baseChange k kbar X ⟶ baseChange k K' X` over
`Spec k`. Open subspaces are compared by preimage of point-sets along this
projection.
-/

@[expose] public section

open CategoryTheory CommRingCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FieldExtension

end AlgebraicGeometry.AlgebraicSpace.FieldExtension
