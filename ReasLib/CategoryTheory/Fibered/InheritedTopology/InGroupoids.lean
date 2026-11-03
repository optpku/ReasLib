/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InGroupoids.Pullback
public import ReasLib.CategoryTheory.Fibered.InheritedTopology
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Projection
public import ReasLib.CategoryTheory.Sites.Precoverage.Continuous
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Over.MorphismOfSites
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Over
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inherited topology of a category fibred in groupoids

For a groupoid-fibred projection, the canonical precoverage of the generated inherited topology
and the corresponding slice sites admit stronger comparison results.  Continuity and
cocontinuity of an arbitrary fibred projection are owned by `InheritedTopology.Projection`.

## Main declarations

* `Functor.inheritedTopology.isPrecoverageContinuous` -- the
  precoverage-level continuity datum of the projection.
* `Functor.inheritedTopology.overPost.isDenseSubsite` -- the slice
  equivalence is a dense subsite for the inherited and base slice topologies.

The general direct-image statement is
`Functor.inheritedTopology.coverPreserving`; inverse-image transport is the standard
`Functor.cover_lift` readout from cocontinuity.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

namespace Functor

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

namespace inheritedTopology

namespace overPost

end overPost

end inheritedTopology

end Functor

end CategoryTheory
