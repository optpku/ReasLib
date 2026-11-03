/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.GlobalSections.Invertible
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback

/-!
# Picard groups under faithfully flat affine base change

Pullback along a faithfully flat affine base change is injective on the Picard
group of a quasi-compact, quasi-separated scheme with semilocal global sections.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AffineBaseChange

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

end AlgebraicGeometry.Scheme.AffineBaseChange
