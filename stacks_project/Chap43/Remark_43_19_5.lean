/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Tor.IntersectionMultiplicity
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u

/- Remark 43.19.5 (1): every Tor module has finite length when the tensor product
of the two nonzero finite modules is supported at the closed point. -/

/- Remark 43.19.5 (2): the Tor modules of the two finite modules vanish in all
sufficiently large degrees, so their Euler characteristic is a finite sum. -/

/- Remark 43.19.5 (3): the sum of the dimensions of the two module supports is
at most the Krull dimension of the regular local ring. -/

/- Remark 43.19.5 (4): below the expected total support dimension, the Tor Euler
characteristic vanishes. -/

/- Remark 43.19.5 (5): the Tor Euler characteristic is nonnegative. -/

/- Remark 43.19.5 (6): when the regular local ring contains a field and the
support dimensions have the expected sum, the Tor Euler characteristic is positive.
Without the field hypothesis, this strict positivity remains conjectural. -/

