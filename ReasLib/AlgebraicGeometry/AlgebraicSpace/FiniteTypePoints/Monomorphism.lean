/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteTypePoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective

/-!
# Characterizations of finite-type points of algebraic spaces

A point of an algebraic space is of finite type if and only if it is the image
of a locally-of-finite-type morphism from a singleton algebraic space, and if
and only if it is the image of a monomorphism that is locally of finite type
from an algebraic space admitting a surjective étale morphism from the
spectrum of a field.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} (x : Points X)

namespace existsSingletonLocallyOfFiniteType

end existsSingletonLocallyOfFiniteType

namespace existsEtaleFieldMono

end existsEtaleFieldMono

end AlgebraicGeometry.AlgebraicSpace
