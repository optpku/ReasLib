/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Amitsur.Acyclic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Standard
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Cech.Amitsur
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Cech.CoproductSingleton

/-!
# Čech–Amitsur comparison for associated modules

This module compares the Čech complexes of finite standard affine covers with
the corresponding Amitsur complexes and records positive-degree vanishing.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits
open SheafOfModules.RingedSite.Cech

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule

end AlgebraicGeometry.Scheme.AssociatedModule
