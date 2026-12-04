/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.AdmissibleSpan.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.BaseChange

/-!
# Finite étale schemes and pushout base change

This module re-exports the finite étale category over a scheme, tools for
admissible spans, and base-change functors along a pushout span. For a morphism
property stable under base change, the pushout comparison functor restricts
objects over the pushout to its two components, with an isomorphism between
their restrictions to the common scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Pushout.IsAdmissibleSpan

end AlgebraicGeometry.Scheme.Pushout.IsAdmissibleSpan
