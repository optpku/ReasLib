/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Henselization.Map
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Pullback

/-!
# Étale cohomology and strict henselization

This module re-exports the strict henselization setup, including maps of
geometric points and étale local rings. It also makes the abelian étale
inverse image and the construction for pullback on global cohomology
available.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale

end
