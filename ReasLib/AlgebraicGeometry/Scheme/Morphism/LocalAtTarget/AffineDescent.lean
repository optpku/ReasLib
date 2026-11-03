/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AffineScheme.StandardMorphisms
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AffineDescent
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc.Refinement
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fppf.Refinement
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Smooth.StandardRefinement
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Syntomic.StandardRefinement
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.AffineDescendsAlong

variable (P : MorphismProperty Scheme.{u})

end AlgebraicGeometry.AffineDescendsAlong
