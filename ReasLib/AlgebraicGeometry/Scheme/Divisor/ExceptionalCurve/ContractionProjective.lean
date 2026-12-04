/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ExceptionalCurve.Contraction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.QuasiProjective

/-!
# Projectivity and contraction of exceptional curves

This module brings together the theory of contractions of exceptional curves,
viewed as blowups at regular closed points of local dimension two, and the
theory of finite type morphisms over Noetherian schemes. It also re-exports the
interfaces for projective and quasi-projective morphisms.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.IsExceptionalCurveFirstKind

end AlgebraicGeometry.IsExceptionalCurveFirstKind
