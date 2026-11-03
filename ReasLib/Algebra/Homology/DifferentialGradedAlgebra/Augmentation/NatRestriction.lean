/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Augmentation
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.NatRestriction

/-!
# Natural-degree restrictions of augmentations

An augmentation of an integer-indexed chain DGA restricts canonically to a map from its
natural-degree complex to the target module in degree zero.  The construction is expressed
through Mathlib's universal description `ChainComplex.toSingle₀Equiv`, so projective-resolution
clients need not reconstruct the same degreewise map.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace ChainDGAlgebra.Augmentation

variable {R : Type u} [CommRing R]
variable {A : ChainDGAlgebra.{u, v} R}
variable {S : Type v} [CommRing S] [Algebra R S]

end ChainDGAlgebra.Augmentation
