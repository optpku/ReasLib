/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.Intersection
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ExceptionalCurve.Contraction

/-!
# Special-fibre components and exceptional-curve contractions

This module re-exports the reduced irreducible components of the closed fibre
over a discrete valuation ring, with their maps to the total space and the
spectrum of the residue field. It also re-exports the exceptional-curve
contraction API, which describes contractions by realizing the source as the
blowup of a closed point with a regular local ring of dimension two.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.IsContraction

end AlgebraicGeometry.IsContraction
