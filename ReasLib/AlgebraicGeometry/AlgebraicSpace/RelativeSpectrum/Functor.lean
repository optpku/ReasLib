/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Atlas
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.CommRingHom
public import Mathlib.CategoryTheory.Yoneda

/-!
# The algebraic-space relative-spectrum functor of points

Scheme-valued points are their actual base morphisms and descended atlas algebra
maps. The algebra targets and composition maps use the canonical commutative
structure sheaf and direct-image owners; representability and concrete atlases
are constructed in the surrounding relative-spectrum leaves.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Functor CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace
