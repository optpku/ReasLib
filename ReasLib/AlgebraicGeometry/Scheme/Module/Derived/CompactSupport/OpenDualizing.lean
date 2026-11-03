/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.NormalizedPairing
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition

/-!
# Structure-sheaf-normalized dualizing objects on a fixed proper compactification

For p=j≫q with j open and q proper, the compactification model of p!O is
the actual derived restriction of the adjunction-defined q!O. Restriction
between nested opens uses the specified derived-pullback compositor.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport

variable {k : Type u} [Field k] {X U U' : Scheme.{u}}
variable (q : X ⟶ Spec (CommRingCat.of k)) [IsProper q]
variable (j : U ⟶ X) [IsOpenImmersion j]

end AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
