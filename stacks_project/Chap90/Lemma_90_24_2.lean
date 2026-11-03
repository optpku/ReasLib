/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Groupoid.Deformation
import StacksCheckRecall

/-!
# Deformation invariants of a smooth groupoid quotient

A smooth groupoid whose object and arrow functors are deformation functors has a
deformation-category quotient, tangent space the cokernel of `ds - dt`, and
infinitesimal automorphism space the kernel of `ds ⊕ dt`.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat

universe u w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/- Lemma 90.24.2: a smooth groupoid of deformation functors has a deformation-category
quotient, tangent space `Coker(ds - dt)`, and infinitesimal automorphism space
`Ker(ds ⊕ dt)`. -/

