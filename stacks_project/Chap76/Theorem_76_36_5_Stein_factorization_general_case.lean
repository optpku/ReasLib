/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.SteinFactorization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.Proper
import StacksCheckRecall

/-!
# Stein factorization, general case

A proper morphism of algebraic spaces factors through the relative
normalization of the target in the source. The first factor is proper with
connected geometric fibres, the second factor is integral, the first factor
pushes the structure sheaf isomorphically onto the intermediate structure
sheaf, and the intermediate space is uniquely identified over the target with
the relative spectrum of the pushed-forward structure sheaf.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) 

/- Theorem 76.36.5 (Stein factorization; general case) -/

/- Theorem 76.36.5 (Stein factorization; general case) (1): the canonical
middle space in the factorization is the normalization of `Y` in `X`. -/

/- Theorem 76.36.5 (Stein factorization; general case) (2): the canonical maps
through the relative normalization compose to `f`. -/

/- Theorem 76.36.5 (Stein factorization; general case) (3): the canonical map
from `X` to the relative normalization is proper. -/

/- Theorem 76.36.5 (Stein factorization; general case) (5): the structure
morphism from the relative normalization to `Y` is integral. -/

/- Theorem 76.36.5 (Stein factorization; general case) (6): the structure-sheaf
map of the morphism to the relative normalization is an isomorphism. -/

/- Theorem 76.36.5 (Stein factorization; general case) (7): the relative
normalization is uniquely isomorphic over `Y` to
`relativeSpec (pushforwardStructureQcAlgebra f)`. -/

/- Theorem 76.36.5 (Stein factorization; general case) (8): the constructed
factorization is a relative-normalization factorization. -/

end AlgebraicGeometry.AlgebraicSpace
