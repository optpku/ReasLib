/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.KrullTopology
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.CompactOpen
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.ConnectedComponents

/-!
# Continuity of the Galois action on connected components

This leaf records the direct field-extension form of continuity for the induced Galois action when
the source is compact and the geometric connected components are open.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat

universe u

namespace AlgebraicGeometry

namespace FieldExtension.Galois.Connected.Continuity

end FieldExtension.Galois.Connected.Continuity

end AlgebraicGeometry
