/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.JacobsonSpace
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.Extension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite

/-!
# Finite residue-field extensions give finite morphisms into decent spaces

On a decent algebraic space, a field-valued point over a closed point of the
base with finite residue-field extension is a finite morphism; it is a closed
immersion when the canonical residue-field map is bijective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Scheme.Hom

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
