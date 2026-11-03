/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InternalHom.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coherence of internal Hom on locally Noetherian schemes

Internal Hom of coherent modules on a locally Noetherian scheme is coherent.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalClosed

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}
variable {F G : X.Modules}
variable [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme.Modules
