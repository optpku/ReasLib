/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Thickening

/-!
# Thickenings of ringed topoi and short exact sequences

This module brings together the theory of thickenings of ringed topoi and the
short exact sequence API. For a thickening, the locally surjective map of structure
sheaves and its kernel give a short exact sequence of modules over the target
structure sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uX vX uY vY w

namespace RingedSite.ToposHom.Thickening

end RingedSite.ToposHom.Thickening
