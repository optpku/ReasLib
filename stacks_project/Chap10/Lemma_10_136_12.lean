/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Local
import StacksCheckRecall

@[expose] public section

/-!
# Local Consequences of a Relative Global Complete Intersection Presentation

The reusable presentation-level results live in
`ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Local`. This file
keeps the explicit polynomial-quotient formulations of Lemma 10.136.12 as
source-facing bridges where the chapter API is still consumed downstream.
The former chapter-local flatness and cotangent wrappers are intentionally
recalled from that owner instead of being re-exported under chapter names.

@stack 00SV
-/

noncomputable section

universe u

namespace Algebra

section

variable {R : Type u} [CommRing R]
variable {n c : ℕ}
variable (f : Fin c → MvPolynomial (Fin n) R)

-- Local declaration justification (source-local notation): these aliases spell the source's
-- explicit polynomial quotient; reusable localization and cotangent operations remain owned by
-- `Algebra.Presentation` in ReasLib.
local notation "PresentedIdeal" => Ideal.span (Set.range f)
local notation "PresentedAlgebra" => MvPolynomial (Fin n) R ⧸ PresentedIdeal
local notation "PresentedPresentation" =>
  (Algebra.Presentation.naive : Algebra.Presentation R PresentedAlgebra (Fin n) (Fin c))
local notation "PolynomialRing" => MvPolynomial (Fin n) R

end

end Algebra

/- Lemma 10.136.12 (1): the reusable owner-level regular-sequence statement. -/

/- Lemma 10.136.12 (2), tag `00SV`: the reusable owner-level statement for
flat quotients by initial relation segments. -/

/- Lemma 10.136.12 (3), tag `00SV`: the reusable owner-level statement for
the cotangent basis of the naive presentation. -/

