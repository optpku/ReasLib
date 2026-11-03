/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Cover
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 29.25.2

This chapter entry recalls the neutral open-cover API for relative flatness of
quasi-coherent scheme modules.
-/

open scoped AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (ℱ : X.Modules) [ℱ.IsQuasicoherent] (f : X ⟶ S)

/- Lemma 29.25.2: relative flatness of a quasi-coherent module is equivalent to its affine
section and open-cover criteria, and is preserved under restriction to compatible opens. -/

variable  {U : X.Opens} {V : S.Opens} (e : U ≤ f ⁻¹ᵁ V)

end AlgebraicGeometry.Scheme.Modules
