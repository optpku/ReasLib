/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Standard
public import ReasLib.AlgebraicGeometry.Scheme.Cover.AffineFamily.Site
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Cech.CoproductSingleton
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small

/-!
# Čech constructions for standard covers

This module gathers finite affine covers for the Zariski, étale, smooth, syntomic, and
fppf topologies, together with the passage from finite families in a site to affine families
over a scheme. It also re-exports the Čech construction for the singleton cover formed
from a coproduct and the small sites for the standard topologies.
-/

@[expose] public section

open AlgebraicGeometry.SmallStandardTopology CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
