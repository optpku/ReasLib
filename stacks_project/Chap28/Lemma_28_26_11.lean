/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.SectionRingProj.OpenImmersion
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 28.26.11: for an ample invertible module `L` on a scheme `X`, a morphism
`f : X ⟶ Proj (RingedSpace.GradedSections.grading L)` with the canonical section-ring
projective properties is an open immersion with dense image. -/

