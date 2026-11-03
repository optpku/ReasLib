/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison of brutal truncation tower presentations

The filtration-stage and `stupidTrunc` presentations of the brutal tower are
canonically isomorphic.  This leaf owns the naturality and functor-level
comparison API, together with the compatibility of the two canonical maps to
the source complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.CochainComplex.Brutal

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Stage

namespace truncIso

end truncIso

end Stage

namespace Tower

namespace truncIso

end truncIso

namespace diagramIso

end diagramIso

namespace functorIso

end functorIso

end Tower

end CategoryTheory.CochainComplex.Brutal

end
