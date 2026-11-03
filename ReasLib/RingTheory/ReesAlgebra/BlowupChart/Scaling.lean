/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Transport
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart
public import ReasLib.RingTheory.ReesAlgebra.Scaling

/-!
# Scaling maps of affine blowup charts

This leaf owns the canonical map induced by the principal scaling
`I ↦ (f) * I` and `a ↦ f * a`.  The construction is separated into the
underlying ring homomorphism and its `R`-algebra enhancement so that later
localization arguments can use whichever layer they need.  It is independent
of the chapter files and only uses the graded Rees-algebra and homogeneous
localization owners.

@stack 0BBI
-/

@[expose] public section

noncomputable section

universe u

open HomogeneousLocalization
open scoped AffineBlowupChart

namespace AffineBlowupChart.Scaling

variable {R : Type u} [CommRing R]

/-! ## Objects -/

/-! ## The map -/

/-! ## Reusable consequences -/

end AffineBlowupChart.Scaling
