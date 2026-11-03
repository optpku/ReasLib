/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject.Regularity.Affine
public import ReasLib.RingTheory.Sequence.Regularity.Localization
public import ReasLib.RingTheory.Sequence.QuasiRegular.MaximalIdeal

/-!
# Regular ideal subobjects on locally Noetherian schemes

For a quasi-coherent ideal subobject on a locally Noetherian scheme, generation by regular,
Koszul-regular, `H₁`-regular, and quasi-regular sequences can be compared at a stalk, on an
affine neighborhood, and on an arbitrary open neighborhood.
-/

@[expose] public section

open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSubobject

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.IdealSubobject
