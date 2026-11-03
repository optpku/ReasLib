/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.Contraction

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.IsContraction

/- Lemma 55.12.1 (1): contracting the last exceptional component produces a regular proper model
with one fewer special-fibre component. -/

/- Lemma 55.12.1 (2): surviving target components are the scheme-theoretic images of the source
components, with unchanged multiplicities. -/

/- Lemma 55.12.1 (3): the geometric intersection form changes by the Schur complement of the
exceptional component's self-intersection. -/

/- Lemma 55.12.1 (4): when a surviving component meets the exceptional component, global
sections on its image map to the global sections of both source components. -/

end AlgebraicGeometry.IsContraction
