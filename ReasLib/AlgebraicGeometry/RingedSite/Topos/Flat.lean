/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module

/-!
# Flat morphisms of ringed topoi

A morphism of site-presented ringed topoi is flat when its
inverse-image structure map is flat: `O_X` is flat as a sheaf of `f⁻¹ O_Y`-modules.
This is exactness of extension of scalars along `f.structureMap`, not exactness of the
geometric module pullback `f.modulePullback`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uX vX uY vY uZ vZ w

namespace RingedSite.ToposHom

section

end

end RingedSite.ToposHom
