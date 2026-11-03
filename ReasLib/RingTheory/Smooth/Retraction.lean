/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Algebra.Retraction.Localization
public import ReasLib.RingTheory.CompleteIntersection.Local.RingHom
public import ReasLib.RingTheory.Extension.Cotangent.FreeGenerators

/-!
# Smoothing retractions

This leaf owns the presentation-independent smoothing retraction attached to a
finitely presented algebra.  Localized maps are expressed as ring-hom
properties, avoiding temporary localized algebra instances.
-/

@[expose] public section

universe u v w

namespace Algebra

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

namespace RetractExtension

namespace Smoothing

end Smoothing

end RetractExtension

end Algebra
