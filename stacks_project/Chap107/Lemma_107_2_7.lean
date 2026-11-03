/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.VersalRing.SmoothLocus
import StacksCheckRecall

/-!
# Smoothness at a finite-type field-valued point

The image `s` is determined by `x0`. The residue compatibility in
`IsVersalRing.residue_iso` identifies it with the image of the closed point of `A`.
Thus the canonical map `Scheme.stalkClosedPointTo A.toS` has source `𝒪_{S,s}`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing
open FiberedCategoryOver.Groupoids
open GroupoidsOver
open AlgebraicGeometry.GroupoidsOver.Predeformation
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 107.2.7: In Situation 107.2.1, for a finite-type field-valued point
and a versal ring, membership in the smooth locus, maximal-ideal-adic formal
smoothness of the canonical base-stalk map, and unobstructedness of the
predeformation category are equivalent. -/

end AlgebraicGeometry.AlgebraicStack
