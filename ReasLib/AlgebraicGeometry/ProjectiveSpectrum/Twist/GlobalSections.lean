/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import Mathlib.Algebra.DirectSum.Internal

/-!
# Global sections of twists on projective spectra

An explicit multiplication on an integral family of twists induces an action of the
nonnegative-graded global sections of the family on the integer-graded global sections of a
twisted module.
-/

@[expose] public section

open CategoryTheory
open Opposite
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u v

namespace AlgebraicGeometry.ProjTwistGlobalSections

variable {A : Type u} {sigma : Type v} [CommRing A] [SetLike sigma A]
  [AddSubgroupClass sigma A]
variable (calA : Nat -> sigma) [GradedRing calA]

/-- The degree-`n` global sections of an integral family of twists. -/
abbrev degree (P : ProjTwistFamily calA) (n : Nat) : Type _ :=
  Γ(P.twist (n : Int), ⊤)

end AlgebraicGeometry.ProjTwistGlobalSections
