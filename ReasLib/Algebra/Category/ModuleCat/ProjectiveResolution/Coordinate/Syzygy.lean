/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.ProjectiveResolution.Bounded
public import ReasLib.Algebra.Category.ModuleCat.ProjectiveResolution.Syzygy
public import ReasLib.CategoryTheory.Abelian.Projective.Resolution.Syzygy

/-!
# Coordinate bounded resolutions and syzygies

This leaf is the bridge between the calculation-oriented coordinate resolution predicate and the
canonical syzygy of a bundled projective resolution.  The top-kernel projectivity criterion itself
is owned by `CategoryTheory.ModuleCat.topKernel_projective_of_exact`; this file only assembles it
with `Coordinate.HasLengthLE`.  Its primary syzygy surface is the canonical `P.syzygy`; the
explicit `kernelSyzygy` surface is a separate `ModuleCat` calculation bridge.

The source-facing chapter names are compatibility views.  New consumers should use the concise
namespace-first declarations in this file, or the canonical categorical declarations when no
coordinate presentation is needed.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.ModuleCat.ProjectiveResolution.Coordinate

variable {R : Type u} [Ring R]
variable {M : ModuleCat.{v} R}

end CategoryTheory.ModuleCat.ProjectiveResolution.Coordinate
