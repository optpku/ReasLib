/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.HahnSeries.RationalExponentPolynomial
public import ReasLib.AlgebraicGeometry.FormalSpectrum.AffineCompletion
import StacksCheckRecall

/-!
# Completing along V(I) versus V(√I)

If `X = Spec(A)` and `T = V(I)` for finitely generated `I`, then `X_/T` is
`Spf` of the `I`-adic completion. Replacing `I` by `√I` need not yield an
isomorphic completed ring, as shown by `RationalExponentPolynomial`.

Local authorized erratum to the displayed source example: the finite polynomial
union is not local or a valuation ring. Its radical ideal is the augmentation
ideal, which is maximal but not unique. The valuation-ring claim belongs to
the completed series ring. Original uploaded source is retained unchanged.
-/

@[expose] public section

universe u

open CategoryTheory

/- Remark 87.20.9 (Warning) (1): completion of Spec(A) along V(I), for a finitely
generated ideal I, is canonically the formal spectrum of the I-adic completion. -/

/- Remark 87.20.9 (Warning) (2): the canonical radical-completion comparison
need not be bijective. -/

/- Remark 87.20.9 (Warning) (3): the radical of (t) is the maximal
augmentation ideal of the finite polynomial union. -/

/- Remark 87.20.9 (Warning) (4): the augmentation ideal satisfies J² = J. -/

/- Remark 87.20.9 (Warning) (5): the canonical residue map identifies the
J-adic completion with the coefficient field. -/

/- Remark 87.20.9 (Warning) (6): the t-adic completion is the rational-exponent
series valuation ring of Example 87.13.2. -/

/- Remark 87.20.9 (Warning) (7): the finite polynomial union injects into its
t-adic completion. -/

