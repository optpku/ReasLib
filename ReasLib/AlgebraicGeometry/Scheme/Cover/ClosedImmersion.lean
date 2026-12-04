/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Zariski
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic

/-!
# Closed immersions and related scheme morphisms

This module re-exports closed immersions, Zariski open covers, and the theory of
étale, smooth, and syntomic morphisms of schemes. The syntomic theory includes
the description by syntomic ring maps on affine neighborhoods and the
complete-intersection condition on local rings of closed fibers.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MorphismProperty

universe u v

namespace AlgebraicGeometry

end AlgebraicGeometry
