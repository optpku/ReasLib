/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocallyConstantPushforward
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# Foundations for pushforward of constructible étale sheaves

This module re-exports constructibility and inverse image on small étale sites.
It also brings together the setting for direct images of finite locally constant
sheaves along finite morphisms and the finite-presentation condition for scheme
morphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u w

namespace CategoryTheory.Sheaf

end CategoryTheory.Sheaf
