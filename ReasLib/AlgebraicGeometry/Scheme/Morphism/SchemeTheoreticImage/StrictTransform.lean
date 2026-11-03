/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Lift
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.StrictTransform.Blowup

/-! 
# Scheme-theoretic images and strict transforms

This file constructs the canonical embedding of the strict transform of a scheme-theoretic
image into a blown-up fiber product and compares it with the image of the lifted morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

namespace Scheme.Hom

end Scheme.Hom

end AlgebraicGeometry
