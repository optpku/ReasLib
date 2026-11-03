/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Cohomology

@[expose] public section

/-!
# Pseudo-coherent complexes on Noetherian schemes

On a Noetherian scheme, pseudo-coherence is characterized by bounded-above coherent
cohomology.
-/

open CategoryTheory
open DerivedCategory.TStructure

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

variable {X : Scheme.{u}} [IsNoetherian X]

end AlgebraicGeometry.Scheme.ModuleDerived
