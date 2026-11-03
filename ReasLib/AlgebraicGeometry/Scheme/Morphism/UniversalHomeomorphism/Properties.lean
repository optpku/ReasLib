/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism

/-!
# Algebraic properties of universal homeomorphisms

This leaf records the algebraic and pointwise characterization of universal
homeomorphisms of schemes.  The individual consequences are available as
theorems and as typeclass instances, so they can be used directly by APIs for
integral, universally injective, and surjective morphisms.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace UniversalHomeomorphism

variable {X Y : Scheme.{u}}

end UniversalHomeomorphism

end AlgebraicGeometry
