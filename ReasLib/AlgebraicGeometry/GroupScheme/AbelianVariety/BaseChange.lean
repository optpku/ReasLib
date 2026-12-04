/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupScheme.AbelianVariety
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over

/-!
# Field extensions and abelian varieties

This module re-exports the definition of an abelian variety as a proper geometrically integral
group scheme over a field. It also exposes field-extension base change for schemes over a field,
including the pullback of their group scheme structures.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.FieldExtension.Over

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end AlgebraicGeometry.FieldExtension.Over
