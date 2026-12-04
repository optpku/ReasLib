/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.WeilCohomology.GradedPullback
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Field extension in the Weil cohomology setting

This module collects graded cohomology pullback and base change for schemes
over a field. For an extension `k → K`, the base change of a scheme over
`k` is its pullback along `Spec K ⟶ Spec k`. The imports provide the
pullback scheme and its projections to the original scheme and to `Spec K`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u v w x y z

namespace WeilCohomology.SchemePreWeilTheory

end WeilCohomology.SchemePreWeilTheory
