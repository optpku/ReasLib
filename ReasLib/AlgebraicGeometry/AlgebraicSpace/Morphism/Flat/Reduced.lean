/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reduced
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Reduced

/-!
# Flat morphisms and reducedness of algebraic spaces

This module re-exports flatness of morphisms of algebraic spaces, tested on étale
scheme squares, and reducedness of algebraic spaces, defined by the existence of a
representable étale locally-surjective atlas from a reduced scheme. It also re-exports
surjectivity on the associated point spaces, flatness of scheme morphisms, and
descent of reducedness along faithfully flat ring homomorphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Flat

end AlgebraicGeometry.AlgebraicSpace.Flat
