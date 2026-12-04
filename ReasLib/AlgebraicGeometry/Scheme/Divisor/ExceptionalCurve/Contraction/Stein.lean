/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ExceptionalCurve.Contraction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Stein.Proper

/-!
# Stein factorization and contraction of exceptional curves

This module re-exports the theory of contractions of exceptional curves of the first kind
together with Stein factorization for proper morphisms. It also exports quasi-finiteness
for scheme morphisms, including the pointwise condition combining finite type and
stalkwise quasi-finiteness.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open Scheme.Hom.FiniteType (QuasiFiniteAt)
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.IsExceptionalCurveFirstKind

end AlgebraicGeometry.IsExceptionalCurveFirstKind
