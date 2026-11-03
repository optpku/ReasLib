/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fppf.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Relative.Flat

/-!
# Fppf descent of relative pseudo-coherence

Relative pseudo-coherence of derived modules with quasi-coherent cohomology can
be tested after pullback along the members of an fppf cover.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.ModuleDerived.IsMPseudoCoherentOver

end AlgebraicGeometry.Scheme.ModuleDerived.IsMPseudoCoherentOver
