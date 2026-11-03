/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Crystalline.Zariski
public import ReasLib.AlgebraicGeometry.Crystalline.Limits

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Crystalline

universe u v w

/- Remark 60.8.6 (Comparison with Zariski site): the source-forgetting functor
induces a morphism from the big crystalline topos to the big Zariski topos. -/

variable {p : ℕ} [Fact p.Prime] (B : AlgebraicGeometry.Scheme.Crystalline.Base.{u} p)

/- Cocontinuity uses the quasi-coherent ideal of the prime-local crystalline base. -/

/- Preservation of all existing limits includes products and fibred products. -/

