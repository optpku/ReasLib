/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.DegreeOneCover
public import stacks_project.Chap27.Lemma_27_10_2

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

/- Lemma 27.10.3: if the degree-one projective basic opens cover `Proj 𝒜`, then every
canonical twisting sheaf is invertible. -/

/- Under the same cover assumption, every standard-open-specified canonical twist
multiplication morphism is an isomorphism. -/

/- Under the same cover assumption, the induced action of a canonical twist on any module
sheaf is an isomorphism. -/

/- Under the same cover assumption, every standard-open-specified associated-module shift
comparison is an isomorphism. -/

