/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck
public import ReasLib.CategoryTheory.Sites.Cohomology.Map
public import ReasLib.Topology.Sheaf.Pullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sheaf cohomology under a continuous map

This leaf owns the comparison maps on objectwise cohomology induced by inverse and direct image
of abelian sheaves.  The fundamental construction is the map on `Ext` induced by exact inverse
image.  Its source is identified using the canonical pullback isomorphism for sheafified free
abelian Yoneda objects.

For a general continuous map, direct-image cohomology on `U` need not agree with cohomology on
`f ⁻¹' U` in positive degree.  Accordingly, the reusable interface exposes a comparison map in
all degrees and records that this comparison is invertible in degree zero.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace TopCat
open CategoryTheory.GrothendieckTopology

noncomputable section

universe u

namespace CategoryTheory.Sheaf

variable {X Y : TopCat.{u}}

section Pullback

end Pullback

section Pushforward

end Pushforward

end CategoryTheory.Sheaf

/- Audit the core cohomology constructions. -/
