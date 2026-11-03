/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Reduced.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.SmoothModels
import StacksCheckRecall

open CategoryTheory

universe u

namespace AlgebraicGeometry.NonsingularProjectiveModel.WithIso

/- Lemma 53.2.9 (1): if a geometrically irreducible curve `X` is proper over `k`, then every
nonsingular projective model of the reduced base change is isomorphic over `K` to the normalization of
`X_K`. -/

/- Lemma 53.2.9 (2): after a finite purely inseparable extension of the ground field, a
geometrically irreducible curve has a smooth nonsingular projective model of its reduced base
change. -/

/- Lemma 53.2.9 (3): if a nonsingular projective model `Y_K` of the reduced base change of a
geometrically irreducible curve is smooth, then the canonical map
`K → Γ(Y_K, 𝒪_{Y_K})` is bijective. -/

/- Lemma 53.2.9 (4): in a commutative diagram of field extensions from `k` to `K`, `K'`, and
`Ω`, if the nonsingular projective models over `K` and `K'` are smooth, then their base changes
to `Ω` are both isomorphic to the model over `Ω`. -/

end AlgebraicGeometry.NonsingularProjectiveModel.WithIso
