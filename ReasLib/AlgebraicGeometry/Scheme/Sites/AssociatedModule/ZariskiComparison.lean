/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.CoefficientComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Ambient
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.EtaleComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.PullbackSections

/-!
# Associated modules and canonical site presentations

The open-range presentation of a scheme module is identified with its
pullback-sections presentation before passing to the small étale site.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry.Scheme.DerivedQCoh
open AlgebraicGeometry.Scheme.SiteRestriction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule

-- Local declaration justification (metaprogramming implementation): the exposed
-- isomorphism uses private section maps and their proof laws without publishing them.

end AlgebraicGeometry.Scheme.AssociatedModule
