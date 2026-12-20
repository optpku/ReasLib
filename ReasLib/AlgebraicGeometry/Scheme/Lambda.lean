/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.SetTheory.Cardinal.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Size

/-!
# Residue-field cardinal bound of a scheme

The invariant `lambda` is the smallest infinite cardinal bounding all residue-field
cardinalities of a scheme.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Cardinal

namespace AlgebraicGeometry.Scheme

/-- The smallest infinite cardinal bounding the cardinalities of residue fields of
a scheme. -/
noncomputable def lambda (T : Scheme.{u}) : Cardinal.{u} :=
  ℵ₀ ⊔ ⨆ t : T, #(T.residueField t)

end AlgebraicGeometry.Scheme
