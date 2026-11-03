/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Field.Rat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineLineQuotient.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineLineQuotient.GenericPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.RelationFiniteFibre

/-!
# Failure of decency for the quotient of the affine line by integer translation

The quotient of the affine line over a field by integer translation carries a canonical
map from the spectrum of the residue field at the generic point of the affine line. The
point class represented by this map admits no representative that is a monomorphism from
the spectrum of a field, so the quotient over the rationals is not decent.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AffineLineQuotient

end AlgebraicGeometry.AlgebraicSpace.AffineLineQuotient
