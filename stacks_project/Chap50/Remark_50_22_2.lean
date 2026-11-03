/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Filtration.Complex.Realization.Degeneration
import StacksCheckRecall

open CategoryTheory
open CategoryTheory.CohomologicalSpectralSequence.Page.One
open CategoryTheory.FilteredComplex.SpectralSequence
open scoped BigOperators

universe u

/- Remark 50.22.2: if Betti numbers of a bounded convergent Hodge-to-de Rham
realization over a characteristic-zero field agree with the Hodge-number sums,
the spectral sequence degenerates at `E₁`. -/

