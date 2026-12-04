/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField
import Mathlib.FieldTheory.Galois.Basic

/-!
# Field extension imports for pre-Weil cohomology

This module re-exports the pre-Weil theory interface and the field-extension
base change of schemes over a field. The base change is the pullback along
`Spec K ⟶ Spec k` for an extension `K/k`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u v w x y z

namespace WeilCohomology.SchemePreWeilTheory

end WeilCohomology.SchemePreWeilTheory
