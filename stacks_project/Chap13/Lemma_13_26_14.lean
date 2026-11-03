/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Compatibility
import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequenceComparison
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 13.26.14

The reusable owner works directly with bounded-below complexes of finite filtered objects. This
keeps boundedness and finiteness in the source type and leaves only enough injectives as the
source-side existence hypothesis.
-/

namespace CategoryTheory.FilteredComplex.RightDerived.Finite

/- Lemma 13.26.14 (`015W`): the filtered right-derived spectral sequence. -/

#check @gradedPieceComplex
#check @underlyingComplex
#check @gradedPieceComplexMap
#check @underlyingComplexMap

/- Functorial conversion to the neutral realization-with-abutment layer. -/

/- Functoriality in the bounded-below finite filtered complex. -/

#check @underlyingMap_id
#check @underlyingMap_comp

/- Independence of choices from the first page onward. -/

end CategoryTheory.FilteredComplex.RightDerived.Finite
