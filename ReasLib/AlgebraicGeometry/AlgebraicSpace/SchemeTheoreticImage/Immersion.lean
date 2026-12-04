/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeTheoreticImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.SchemeTheoreticDensity
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reduced
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dominant

/-!
# Scheme-theoretic images and immersions of algebraic spaces

This module re-exports scheme-theoretic images, characterized as least
closed-immersion factorizations, and scheme-theoretic density of open
immersions, tested by pullback to étale scheme charts. It also brings
together reducedness via étale atlases and dominance via density on
underlying point spaces.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.AlgebraicSpace.IsSchemeTheoreticImage

end AlgebraicGeometry.AlgebraicSpace.IsSchemeTheoreticImage
