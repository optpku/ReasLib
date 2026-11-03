/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Semicontinuity.Defs
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension.Target
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.Flat

/-!
# Fibre dimension of flat morphisms

Fibre dimension is constant along suitable specializations for flat, locally finitely
presented morphisms of schemes. For flat morphisms of finite presentation, the target-indexed
fibre-dimension function is lower semicontinuous.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

namespace FinitePresentation

end FinitePresentation

end AlgebraicGeometry.Scheme.Hom
