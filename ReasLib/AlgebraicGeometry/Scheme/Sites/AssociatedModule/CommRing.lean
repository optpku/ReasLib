/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.StandardSmall

/-!
# Commutative structure sheaves for associated modules

This module retains the commutative-ring structure of the global-functions
presheaves used by standard-site associated-module constructions. The
coefficient rings and modules are universe-lifted so that categorical flatness
is available on the large standard sites.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.Over

variable {C : Type w} [Category.{v} C] {S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Over

namespace AlgebraicGeometry.Scheme.Modules

variable {C : Type w} [Category.{v} C] {S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.AssociatedModule

namespace StandardSmall

end StandardSmall

end AlgebraicGeometry.Scheme.AssociatedModule
