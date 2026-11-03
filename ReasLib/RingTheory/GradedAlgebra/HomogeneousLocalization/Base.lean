/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Algebra
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Module.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Base-ring structures on homogeneous localizations

This leaf is the base-change companion to the module degree-zero construction.  The algebra
instances live in the narrower `Algebra` leaf; this file adds the module bridge and the finite-type
specialization while retaining the historical `Base` import path.
-/

@[expose] public section

noncomputable section

universe u v w x

namespace HomogeneousLocalization.Base

variable {ι : Type u} [AddCommMonoid ι] [DecidableEq ι]
variable {R : Type v} {S : Type w}
-- The base module factors through the homogeneous-localization algebra, so use the same
-- additive-subgroup grading boundary as `HomogeneousLocalization.Algebra`.
variable [CommRing R] [CommRing S] [Algebra R S]

end HomogeneousLocalization.Base

namespace HomogeneousLocalization.Away

variable {ι : Type w} [AddCommMonoid ι] [DecidableEq ι]
variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]
variable (𝒜 : ι → Submodule R S) [GradedAlgebra 𝒜]

end HomogeneousLocalization.Away
