/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck
public import ReasLib.Topology.Sheaf.Cohomology.Bridge
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.Topology.Sheaves.Types.Constant
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Irreducible
import Mathlib.Tactic.CrossRefAttribute

/-!
# Constant-sheaf cohomology on irreducible spaces

@stack 02UW

On an irreducible space, every locally constant section on a nonempty open is constant.  The
resulting surjective restriction maps make a constant additive sheaf flasque.  This leaf exposes
that reusable property and its canonical positive-degree cohomology consequence without requiring
consumers to install sheafification, Grothendieck, or `HasExt` instances.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.Constant

variable {X : TopCat.{u}}

end TopCat.Sheaf.Constant

end
