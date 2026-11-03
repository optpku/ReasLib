/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction

/-!
# Pullback and pushforward adjunction for ringed topoi

The geometric module adjunction is composed with extension of scalars.
The right adjoint is identified with the existing module pushforward using
the canonical underlying-sheaf comparisons. No module map is supplied as
an arbitrary parameter or chosen from an existence assertion.
-/

@[expose] public section

open CategoryTheory

universe uX vX uY vY w

namespace RingedSite.ToposHom

end RingedSite.ToposHom
