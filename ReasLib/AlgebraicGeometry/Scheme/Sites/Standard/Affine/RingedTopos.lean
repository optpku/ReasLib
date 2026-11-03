/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.Ring.KanExtension
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Hom
public import ReasLib.AlgebraicGeometry.Scheme.Sites.LiftedStructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.AffineComparison
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous

/-!
# Ringed-topos comparison for affine standard sites

This module equips the affine standard site with the canonical inverse image of
the big structure sheaf and records the bundled comparison with the big ringed
topos.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.StandardTopology.Affine

end AlgebraicGeometry.StandardTopology.Affine
