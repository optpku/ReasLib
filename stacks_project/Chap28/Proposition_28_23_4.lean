/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Grothendieck
import StacksCheckRecall

@[expose] public section

universe u

section

/- Proposition 28.23.4: for every scheme `X`, the category of quasicoherent modules on `X`
is Grothendieck abelian. -/

variable (X : AlgebraicGeometry.Scheme.{u})

variable (ℱ : AlgebraicGeometry.Scheme.QCoh X)

end
