/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Topology.Constructible

/-!
# Constructibility and morphisms of finite presentation

This module re-exports constructible and locally constructible subsets of
schemes, together with the constructible topology on spectral spaces. It also
re-exports the theory of morphisms locally of finite presentation, defined
using the induced ring maps on affine opens.
-/

@[expose] public section

open Topology

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
