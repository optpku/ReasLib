/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Topology.Sheaves.LocallySurjective
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalGeneration
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject.Kernel

/-!
# Criteria for closed immersions of schemes

Closed immersions can be detected on an affine open cover or from the underlying closed embedding
and the induced morphism of structure sheaves. The latter description can also record the
quasi-coherence or local generation of the kernel ideal sheaf.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

namespace IsClosedImmersion

end IsClosedImmersion

end AlgebraicGeometry
