/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.IsoOverOpen.PuncturedStalk.FiniteFamily
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.FiniteNormalizedSequenceSupport

/-!
# Finite families of punctured stalks and normalized blowups

This module re-exports base change at the punctured stalks of a finite family of closed points
for morphisms of finite presentation that are isomorphisms over a fixed open. It also re-exports
support for finite sequences of normalized blowups.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.FinitePresentationIsoOverOpen.puncturedStalkBaseChange

end AlgebraicGeometry.FinitePresentationIsoOverOpen.puncturedStalkBaseChange
