/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.AlgHom.Factorisation

/-!
# Smooth factorisations killing an ideal

This file refines a smooth factorisation by recording that its source map
kills a specified ideal.  Nilpotence and approximation hypotheses belong in
existence theorems, not in this reusable factorisation object.
-/

@[expose] public section

universe u v w

namespace AlgHom.Factorisation.Smooth

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]

/-- A smooth factorisation whose source map kills a specified ideal. -/
@[stacks 07CL "smooth factorisation killing an ideal"]
structure Killing (f : A →ₐ[R] B) (J : Ideal A) where
  /-- The underlying smooth factorisation. -/
  base : AlgHom.Factorisation.Smooth f
  /-- The specified ideal vanishes in the smooth midpoint. -/
  kills : J ≤ RingHom.ker base.fromSource.toRingHom

namespace Killing

variable {f : A →ₐ[R] B} {J : Ideal A}

/-- The smooth midpoint of an ideal-killing factorisation. -/
abbrev mid (F : Killing f J) := F.base.mid

/-- The source map of an ideal-killing factorisation. -/
noncomputable abbrev fromSource (F : Killing f J) : A →ₐ[R] F.mid :=
  F.base.fromSource

/-- The target map of an ideal-killing factorisation. -/
noncomputable abbrev toTarget (F : Killing f J) : F.mid →ₐ[R] B :=
  F.base.toTarget

/-- Attach an ideal-killing condition to a smooth factorisation. -/
def of (F : AlgHom.Factorisation.Smooth f)
    (kills : J ≤ RingHom.ker F.fromSource.toRingHom) : Killing f J :=
  { base := F
    kills := kills }

/-- Forget the ideal-killing condition while retaining finite presentation
of the midpoint. -/
def toFinite (F : Killing f J) : AlgHom.Factorisation.Finite f :=
  F.base.toFinite

end Killing

end AlgHom.Factorisation.Smooth
