/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.Different.Invertible
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.Different.Norm
import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.TraceSection
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory SheafOfModules
open scoped AlgebraicGeometry

universe u

/- Lemma 49.9.7 (1): if the relative dualizing sheaf is invertible, then the
different is a locally principal closed subscheme. -/

/- Lemma 49.9.7 (2): for a finite morphism, locally a generator of the different has norm
generating the same ideal as the discriminant of a basis. -/

/- Lemma 49.9.7 (3): if the morphism is étale at every associated point of the
source, then the different is an effective Cartier divisor. -/

/- Lemma 49.9.7 (4): if the morphism is étale at every associated point of the
source, then the different is an effective Cartier divisor whose associated sheaf
is isomorphic to the relative dualizing sheaf. -/

/- Lemma 49.9.7 (5): for an effective Cartier different, the section-preserving
comparison with the relative dualizing sheaf is unique. -/

