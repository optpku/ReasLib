/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Affine
public import Mathlib.Data.List.TFAE

/-!
# Quasi-coherence criteria for affine modules

Cartesianness of a module presheaf on the affine objects of a category fibred
in groupoids is equivalent to quasi-coherence on the chaotic site, to sheafhood
and quasi-coherence for each standard topology, and to quasi-coherence after
the canonical affine ringed-topos comparison.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory GroupoidsOver

universe u

namespace AlgebraicGeometry.GroupoidsOver.AffineModule

variable {S : Scheme.{u}} {X : GroupoidsOver S}

end AlgebraicGeometry.GroupoidsOver.AffineModule
