/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Basic
public import ReasLib.RingTheory.RingHom.Syntomic.Basic
public import Mathlib.RingTheory.RingHom.Smooth
public import ReasLib.RingTheory.Algebra.Retraction.Localization
public import ReasLib.RingTheory.CompleteIntersection.Local.RingHom
public import ReasLib.RingTheory.Extension.Cotangent.FreeGenerators

/-!
# Relative complete-intersection retractions

@stack 07CG

This leaf constructs smooth retract extensions of syntomic algebras whose
composite over the original base is a relative global complete intersection.
-/

@[expose] public section

universe u v w

namespace Algebra

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

namespace RetractExtension

/-- A retract extension which is smooth over its source, flat over the base,
and a relative global complete intersection over the base. -/
@[stacks 07CG "relative complete-intersection retract extension"]
structure RelativeCI (R : Type u) (A : Type v) [CommRing R] [CommRing A]
    [Algebra R A] where
  /-- The underlying retract extension. -/
  base : RetractExtension.{u, v, w} R A
  /-- The extension is smooth over its source algebra. -/
  [smooth : Smooth A base.carrier]
  /-- The extension is flat over the original base ring. -/
  [flat : Module.Flat R base.carrier]
  /-- The extension is a relative global complete intersection over the base. -/
  [relativeCI : IsRelativeGlobalCompleteIntersection R base.carrier]

attribute [instance] RelativeCI.smooth RelativeCI.flat RelativeCI.relativeCI

namespace RelativeCI

/-- Refine a retract extension carrying smoothness, base flatness, and relative
complete-intersection instances. -/
def of (E : RetractExtension.{u, v, w} R A) [Smooth A E.carrier]
    [Module.Flat R E.carrier]
    [IsRelativeGlobalCompleteIntersection R E.carrier] : RelativeCI R A where
  base := E
  smooth := inferInstance
  flat := inferInstance
  relativeCI := inferInstance

end RelativeCI

namespace Smoothing

end Smoothing

end RetractExtension

end Algebra
