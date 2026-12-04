/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Specialization.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyCatenary
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.RelativeFunction

/-!
# Dimension theory over universally catenary algebraic spaces

This module re-exports dimension functions on specialization orders, which decrease by one
along immediate specializations. It also brings together the imports for universal catenarity
of algebraic spaces and for relative dimension, including transcendence degrees of residue
field extensions and composition of finite-type morphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

end AlgebraicGeometry.AlgebraicSpace.Hom
