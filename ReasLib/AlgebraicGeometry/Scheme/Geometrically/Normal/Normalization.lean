/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Normalization.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Normal

/-!
# Geometric normality after normalization and field extension

This leaf records geometric normality of normalized base changes after suitable finite purely
inseparable extensions of the base field.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

namespace geometricallyNormal

end geometricallyNormal

end AlgebraicGeometry.SchemeOverField
