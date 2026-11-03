/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Devissage
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/- Lemma 30.12.5: For a Noetherian scheme and an integral closed representative of an
irreducible closed support, a two-out-of-three property that holds on ideal-sheaf pushforwards
from proper integral closed subsets and on one generically rank-one coherent model holds for
every coherent sheaf supported there. -/

