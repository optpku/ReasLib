/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.RingTheory.Ideal.HilbertSamuel.Multiplicity

universe u v

/- Definition 43.15.1 (1): at every degree at least `Module.supportDim R M`,
degree-`d` multiplicity is zero above the support dimension and is `d!` times the leading
coefficient of the Hilbert--Samuel `χ`-polynomial in the top degree. -/

/- Definition 43.15.1 (2): the unindexed multiplicity of `M` for an ideal of definition `I`
is its degree-`d` multiplicity when `d = Module.supportDim R M`. -/

