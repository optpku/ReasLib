/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections

/-!
# Integral closures in global sections

This module studies the integral closure of a base field in the global
functions of a scheme over that field.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The integral closure of the base field of `f` in the bundled global-sections algebra. -/
@[stacks 04MI "base-field integral-closure subalgebra"]
noncomputable abbrev baseFieldIntegralClosureAlg {X : Scheme.{u}} {k : Type u} [Field k]
    (f : X ⟶ Spec (CommRingCat.of k)) : Subalgebra k (globalSectionsAlg f) :=
  integralClosure k (globalSectionsAlg f)

/-- The integral closure of the base field of `f` in the global sections ring, viewed as a
subring of that global sections ring. -/
@[stacks 04MI "base-field integral-closure subring"]
noncomputable def baseFieldIntegralClosure {X : Scheme.{u}} {k : Type u} [Field k]
    (f : X ⟶ Spec (CommRingCat.of k)) : Subring (Scheme.globalSectionsRing X) :=
  (baseFieldIntegralClosureAlg f).toSubring

end AlgebraicGeometry.Scheme.Hom
