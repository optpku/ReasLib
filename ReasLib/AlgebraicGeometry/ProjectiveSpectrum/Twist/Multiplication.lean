/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal

/-!
# Multiplication of twists on projective spectra

An explicit multiplication on an integral family of twists induces the corresponding action of
one twist on a module tensored with another twist.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace AlgebraicGeometry

variable {A : Type u} {sigma : Type v} [CommRing A] [SetLike sigma A]
  [AddSubgroupClass sigma A]
variable {calA : Nat -> sigma} [GradedRing calA]

namespace ProjTwistFamily

end ProjTwistFamily

section

variable (calA : Nat -> sigma) [GradedRing calA]

end

end AlgebraicGeometry
