/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Precoverage

/-!
# Smooth covering families of algebraic spaces

Smooth covering families are jointly surjective families of smooth morphisms,
expressed through the canonical morphism-property precoverage.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {ι : Type v}

namespace SmoothCovering

end SmoothCovering

end AlgebraicGeometry.AlgebraicSpace
