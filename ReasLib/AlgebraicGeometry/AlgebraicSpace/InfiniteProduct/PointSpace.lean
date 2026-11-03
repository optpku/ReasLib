/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.Sober
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.InfiniteProduct.Quotient

/-!
# Points of the infinite product quotient

The point space is the quotient of the product spectrum by the relation induced by the
presentation. Over a finite field it is irreducible, with a generic point given by the
common image of the coordinate points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.InfiniteProduct

end AlgebraicGeometry.AlgebraicSpace.InfiniteProduct
