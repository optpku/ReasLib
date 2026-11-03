/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.Topology.Connected.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Basic

/-!
# Galois actions on connected components after field extension

The canonical actions use the inverse on `Gal(K / k)` and the direct element
on its opposite.  This records the contravariant nature of `Spec` once, so
applications can use the ordinary `•` notation without rebuilding pullback
maps.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace FieldExtension.Galois.Connected

end FieldExtension.Galois.Connected

end AlgebraicGeometry
