/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Comparison

/-!
# Étale relocalization and fppf comparison imports

This module collects the small-to-big étale relocalization imports and the
infrastructure for comparison with fppf sites. The bundle includes morphisms
of sites, sheaf extension for standard scheme topologies, and the flatness
and finite presentation properties of syntomic morphisms.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.SmallToBig

end AlgebraicGeometry.Scheme.Etale.SmallToBig
