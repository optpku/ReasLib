/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationAdjunction
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Sheaf.InternalModule

/- 66.26.1.1: Restriction of module sheaves is canonically isomorphic to pullback. -/

/- The following comparisons identify underlying module restriction with actual
small-topos inverse image via postcomposition on the small étale sites. These are
canonical natural isomorphisms of functors. The module action is induced by the
identity-on-sections comparison of structure sheaves. -/

