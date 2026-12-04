/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Affine.Empty
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Affine.MayerVietoris
public import ReasLib.CategoryTheory.Sites.TopologyComparison.AbsoluteDerived
public import ReasLib.CategoryTheory.Sites.Derived.Sections.MayerVietoris

/-!
# Derived descent on the affine Zariski site

This module collects the empty affine open and the Mayer–Vietoris setup for the
small affine Zariski site. It also exports derived direct image for a comparison
of two Grothendieck topologies on the same category, together with the
restriction maps and Mayer–Vietoris construction for derived sections.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology
open CategoryTheory.GrothendieckTopology.Derived
open CategoryTheory.GrothendieckTopology.Derived.Sections.MayerVietoris
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AffineZariski

end AlgebraicGeometry.Scheme.AffineZariski

end
