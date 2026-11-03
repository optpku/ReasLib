/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Skyscraper
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Curve.LocallyNoetherian
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Stalk.Nagata
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Stalk.Quotient
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Structure
public import ReasLib.RingTheory.Normalization.Basic

@[expose] public section

/-!
# Local normalization data of reduced Nagata curves

This leaf owns global normalization properties and the stalkwise and quotient
API for reduced Nagata curves.  Completion-specific facts live in the sibling
`Nagata/Completion` leaf.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Normalization.Curve.Nagata

variable {X : Scheme.{u}} [IsReduced X] [Nagata X]

namespace Structure

end Structure

namespace Local

namespace Quotient

end Quotient

end Local

end AlgebraicGeometry.Scheme.Normalization.Curve.Nagata
