/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.SectionRingProj.RatioOpen
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 28.28.2: an ample section-ring projective morphism maps its source into the degree-one
ratio open. -/

/- The ratio open is the greatest open on which the corresponding twists are invertible and
their multiplication maps are isomorphisms. -/

/- Every degree of a canonical comparison along an ample section-ring projective morphism is an
isomorphism. -/

