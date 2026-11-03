/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.FieldTheory.IsSepClosed
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.IrreducibleComponents
public import ReasLib.Topology.IrreducibleComponents.Equiv

/-!
# Galois actions on irreducible components after field extension

The canonical actions use the inverse on `Gal(K / k)` and the direct element
on its opposite. This records the contravariant nature of `Spec` once, while
the lower topological leaf owns the component correspondence of a
homeomorphism.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace FieldExtension.Galois.Irreducible

end FieldExtension.Galois.Irreducible

end AlgebraicGeometry
