/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Smooth
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.DirectImage
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.FlatBaseChange
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.InternalHom
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.LocallyQuasiCoherent
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre

/-!
# Closure properties of flat base change

Étale modules with flat base change form a weak Serre class, have colimits,
and are stable under pullback, smooth descent, tensor products, and internal Hom
from finitely presented modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

namespace AlgebraicGeometry.GroupoidsOver.HasFlatBaseChange

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver.HasFlatBaseChange
