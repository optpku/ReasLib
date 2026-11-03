/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.OpenCohomology

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

universe u

/- Remark 36.7.7 (Warning): on an affine scheme, the canonical degree-one comparison from
derived quasicoherent sections on a quasi-compact open to cohomology of the underlying additive
sheaf need not be invertible, even at an injective module where its source vanishes. -/

/- The canonical comparison is defined for every scheme, open subset, and degree. -/

/- The affine counterexample retains the injective module, quasi-compact open, vanishing
derived-sections source, and nonvanishing underlying-sheaf cohomology target. -/

/- A comparison from degree-one derived quasicoherent sections to underlying-sheaf cohomology
cannot be invertible at an object where its source vanishes and its target does not. -/

