/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Diagonal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Finite.AffineDescent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Integral.Approximation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Separated.Descent

/-!
# Affine descent for universally closed morphisms

This module re-exports base change along inverse systems with affine transition
morphisms and criteria for affineness involving affine diagonals. It brings these
together with the theory of finite morphisms, integral approximation, and descent
of separatedness.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
