/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Standard
public import ReasLib.AlgebraicGeometry.Scheme.Cover.AffineFamily.Refinement
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc.Coproduct
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Standard

/-!
# Standard scheme coverings and coproducts

This module reexports standard scheme coverings and operations on finite affine families,
including reindexing, composition, and formation of singleton families. It also collects the
imports for passing from an fpqc family to its coproduct morphism and for restricting chosen
big sites to the standard scheme precoverages.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
