/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Homotopy
public import ReasLib.RingTheory.CotangentComplex.Homotopy
import StacksCheckRecall

/-!
# Diagonal factorization of cotangent functoriality

A diagonal factorization of a commutative square of ring maps makes the induced map of
standard resolutions homotopic to the composite through the identity-algebra resolution, and
therefore makes the functoriality map of cotangent complexes homotopic to zero.
-/

open CategoryTheory
open CategoryTheory.CommRingCat.Under.PolynomialResolution

universe u

/- Remark 92.6.3 (1): a diagonal making both triangles commute identifies the map of standard
resolutions up to simplicial homotopy with the composite through that diagonal. -/

/- Remark 92.6.3 (2): under the same diagonal hypotheses the scalar-extended functoriality map
of cotangent complexes is homotopic to zero. -/

