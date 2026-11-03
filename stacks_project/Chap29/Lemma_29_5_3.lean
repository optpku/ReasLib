/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Support
import StacksCheckRecall

open AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (ℱ : X.Modules) [ℱ.IsQuasicoherent] [ℱ.IsFiniteType]

/- Lemma 29.5.3 (1): the support of a finite-type quasi-coherent module sheaf is closed. -/

/- Support membership is equivalent to the existence of a nonzero stalk element. -/

/- Support membership is equivalent to nontriviality of the residue-field fiber. -/

variable (f : Y ⟶ X)

/- Pullback preserves finite type. -/

/- The support of a pullback is the inverse image of the original support. -/

end AlgebraicGeometry.Scheme.Modules
