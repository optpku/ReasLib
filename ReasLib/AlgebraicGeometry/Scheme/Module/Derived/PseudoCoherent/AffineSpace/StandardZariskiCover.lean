/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.AffineSpace.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.StandardZariskiCover
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pseudo-coherence and standard Zariski covers of affine space

This module reexports derived restriction to open subschemes alongside the framework for
pseudo-coherence on affine space. It also provides standard Zariski covers of a scheme, whose
members are the principal opens of a finite family of global sections.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry
namespace RingedSpace
namespace ModuleDerived
namespace IsMPseudoCoherent

end IsMPseudoCoherent
end ModuleDerived
end RingedSpace
end AlgebraicGeometry
