/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.PolynomialSite.QuillenSpectralSequence
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CommAlgCat.Over.Polynomial.Site
open CategoryTheory.CategoryHomology

universe u

/- Theorem 92.12.4 (Quillen spectral sequence). A surjective map of commutative rings
admits a spectral sequence with symmetric-power differential-sheaf homology on its
first page and convergence to the derived self-tensor Tor abutment. -/

