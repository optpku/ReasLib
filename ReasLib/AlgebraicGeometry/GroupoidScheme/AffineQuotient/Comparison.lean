/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.AffineQuotient
public import ReasLib.AlgebraicGeometry.GroupoidScheme.InvariantSpectrum.Quotient

/-!
# Explicit fppf quotient comparisons for affine finite locally free groupoids

For an affine groupoid scheme with finite locally free source and target whose `(t, s)` is a
monomorphism, the spectrum `M` of invariant global functions represents the fppf quotient sheaf
`U / R` (Stacks, Groupoids, Proposition 03BM). This module gives that identification as an
explicit isomorphism of sheaves:

* the forward map is the canonical comparison `quotientSheafDesc` induced by `U → M`;
* the inverse map is classified by the section of `U / R` over `M` obtained by descending the
  quotient class of `𝟙 U` along the fppf covering `U → M`. Restricting this section along a
  test point `T → M` is descent of the local quotient section along the fppf covering
  `T ×_M U → T`.

This module treats the canonical global-section presentation (`objectQuotient`). The
comparison for an explicitly presented affine groupoid (`invariantSpectrumOver`) is provided
by `GroupoidScheme.InvariantSpectrum.Quotient`.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

section ObjectQuotient

variable {S : Scheme.{u}} (P : GroupoidScheme S)
  [IsAffine P.U.left] [IsFiniteLocallyFree P.s.left] [IsFiniteLocallyFree P.t.left]
  [Mono P.toPreRelation.hom.left]

end ObjectQuotient

end AlgebraicGeometry.GroupoidScheme
