/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.LocallyNoetherian
public import ReasLib.RingTheory.AdicCompletion.AnalyticallyUnramified

/-!
# Normalization and analytically unramified local rings

This module brings together the prerequisites for normalizing locally
Noetherian schemes with the theory of finite and étale morphisms. It
also re-exports analytical unramifiedness for local rings and their prime
quotients, defined by reducedness of the maximal-ideal adic completion.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Normalization

end AlgebraicGeometry.Scheme.Normalization
