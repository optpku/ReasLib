/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Specialization.SmoothProper
public import ReasLib.Topology.Category.ProfiniteGrp.PrimeToP
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory
open AlgebraicGeometry
open ProfiniteGrp

universe u w

/- Theorem 58.30.3 (1): if `f : X ⟶ S` is smooth and proper with geometrically connected
fibres, and `s' ↝ s` is a specialization with `ringChar κ(s) = p` prime, then the étale
specialization map `π₁(X_{s̄'}) → π₁(X_{s̄})` is surjective. -/

/- Theorem 58.30.3 (2): under the same hypotheses, the specialization map induces an
isomorphism of maximal prime-to-`p` quotients
`π₁'(X_{s̄'}) ≅ π₁'(X_{s̄})`. -/

