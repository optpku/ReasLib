/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback

/-!
# Relative flatness and quasi-coherent pullback

This module re-exports the base-change setting for relatively flat
quasi-coherent module sheaves, where pullback takes a sheaf flat over the
original base to one flat over the new base. It also exposes quasi-coherence
as an object property in the fibres of the module-sheaf descent pseudofunctor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace FlatQCoh

end FlatQCoh

end AlgebraicGeometry.Scheme
