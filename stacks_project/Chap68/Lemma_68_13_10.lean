/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidualSpace.Factorization
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 68.13.10: A morphism of algebraic spaces over a scheme from a reduced
space whose image is contained in `{x}` factors through the residual space at
`x`, provided `x` is represented by a quasi-compact monomorphism from the
spectrum of a field. The field-valued-point check below records factorization
through that specified field spectrum. -/

