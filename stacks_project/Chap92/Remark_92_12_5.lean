/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.PolynomialSite.QuillenSpectralSequence.LowDegree

/-!
# Low-degree terms of the Quillen spectral sequence

In the situation of Theorem 92.12.4, the first page contains the column-one cotangent terms,
the diagonal exterior-power terms, and off-diagonal symmetric-power homology terms. Its
horizontal differential supplies the two edge-map families and the low-degree five-term exact
sequence below.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open Algebra
open CommAlgCat.Over.Polynomial.Site
open CategoryTheory.CategoryHomology
open CategoryTheory.HomologicalComplex.Filtered
open scoped DerivedTensorChangeOfRings DerivedTensorWithAlgebra ZeroObject

noncomputable section

universe u

/- Remark 92.12.5 -/

/- The full first-page formula retains the off-diagonal symmetric-power homology terms. -/

/- Remark 92.12.5: polynomial-site homology computes cotangent homology. -/

/- Remark 92.12.5: the first polynomial-site homology is conormal. -/

/- Remark 92.12.5: diagonal symmetric-power homology is exterior power. -/

/- Remark 92.12.5: degree-one Tor is conormal. -/

