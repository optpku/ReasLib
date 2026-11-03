/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Properties
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Genus
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Product.Properties

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.Scheme.DerivedQCoh
open CategoryTheory.Limits

universe u

/- Remark 53.11.2 (1): for a proper variety `X` over a field, its arithmetic genus is
`(-1) ^ X.dimension * (χ(X, 𝒪_X) - 1)`. -/

/- Remark 53.11.2 (2): for a smooth proper variety `X`, its geometric genus is
`dim_k H⁰(X, Λ[X.dimension] Ω[X.hom.toShHom])`. -/

/- Remark 53.11.2 (3): the dualizing module of a smooth proper `d`-dimensional variety is
isomorphic to `Λ[d] Ω[f.toShHom]`. -/

/- Remark 53.11.2 (4): on a smooth proper surface over an algebraically closed field, the
difference between geometric and arithmetic genus is its irregularity. -/

/- Remark 53.11.2 (5): the geometric genus of a smooth proper surface over an algebraically
closed field is at least its arithmetic genus. -/

/- Remark 53.11.2 (6): the irregularity of a product of two smooth projective geometrically
irreducible curves is the sum of their genera. -/

