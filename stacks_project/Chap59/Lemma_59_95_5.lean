/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.Dimension.StrictHenselization
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

/- Lemma 59.95.5: if `X` is of finite type over a field `K`, then at a point `x`
there is a map from the separable closure of the rational function field with
`a = trdeg_K κ(x)` variables to a strict henselization of the stalk.  Its
residue field is purely inseparable over that field, and the strict
henselization is presented as a filtered colimit of finite-type algebras whose
Krull dimensions are bounded by `d - a`, where `d = dim_x X`. -/

end AlgebraicGeometry
