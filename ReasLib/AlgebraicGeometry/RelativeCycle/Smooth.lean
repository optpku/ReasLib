/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RelativeCycle
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Relative cycles on smooth morphisms

This module re-exports relative cycles and cycles on scheme-theoretic fibres,
together with smooth morphisms and locally constant functions. The fibre cycle
module supplies the dimension function on each fibre using relative dimension
over the corresponding residue field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeCycle

end AlgebraicGeometry.RelativeCycle
