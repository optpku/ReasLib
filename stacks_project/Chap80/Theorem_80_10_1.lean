/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FlatAtlas

/-!
# Final bootstrap of algebraic spaces

An fppf sheaf on schemes over `S` is an algebraic space under any of the six
quotient or flat-atlas criteria below. The locally injective and locally surjective
comparison from the quotient presheaf expresses `F = U / R` after fppf
sheafification, while preserving the Type `u` quotient-presheaf universe.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Theorem 80.10.1 (1). A flat locally finitely presented equivalence-relation groupoid in algebraic spaces has
an algebraic-space quotient: an fppf sheaf locally bijective to its quotient presheaf is
an algebraic space. -/

/- Theorem 80.10.1 (2). A flat locally finitely presented equivalence-relation groupoid scheme has an
algebraic-space quotient: an fppf sheaf locally bijective to its quotient presheaf is
an algebraic space. -/

/- Theorem 80.10.1 (3). An fppf sheaf admitting a morphism from an algebraic space that is representable by
algebraic spaces, surjective, flat, and locally of finite presentation is an algebraic space. -/

/- Theorem 80.10.1 (4). An fppf sheaf admitting a morphism from a scheme that is representable by algebraic
spaces, surjective, flat, and locally of finite presentation is an algebraic space. -/

/- Theorem 80.10.1 (5). An fppf sheaf with diagonal representable by algebraic spaces and a surjective, flat,
locally finitely presented morphism from an algebraic space is an algebraic space. -/

/- Theorem 80.10.1 (6). An fppf sheaf with diagonal representable by schemes and a surjective, flat, locally
finitely presented morphism from a scheme is an algebraic space. -/

/- Isomorphism invariance. If two functors on schemes over a base are isomorphic and the second is an algebraic
space, then the first is an algebraic space. -/

/- Theorem 80.10.1 (4), scheme-representable branch. An fppf sheaf admitting a morphism from a scheme that is representable by schemes,
surjective, flat, and locally of finite presentation is an algebraic space. -/

end AlgebraicGeometry.AlgebraicSpace
