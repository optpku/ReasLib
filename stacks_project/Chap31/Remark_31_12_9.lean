/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.Category
import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.Monoidal
import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.Counterexample
import StacksCheckRecall

open CategoryTheory
open AlgebraicGeometry

universe u

/- Remark 31.12.9: on an integral locally Noetherian scheme, reflexive hull is left adjoint to
the inclusion of coherent reflexive modules into coherent modules. -/

#check AlgebraicGeometry.Scheme.Modules.ReflexiveCounterexample.scheme
#check AlgebraicGeometry.Scheme.Modules.ReflexiveCounterexample.sheaf

