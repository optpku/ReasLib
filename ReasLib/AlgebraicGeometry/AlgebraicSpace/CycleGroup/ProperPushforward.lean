/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.IntegralImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidueField.Degree
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Transfer
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyCatenary
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper.Composition
public import ReasLib.Topology.Specialization.Dimension

/-!
# Proper pushforward of cycles on algebraic spaces

The proper pushforward of a cycle along a morphism of good algebraic spaces
weights fibres of `Points.map` by residue degree when relative dimension is
preserved, and otherwise by zero. This realises `f_*` on cycle groups of a
fixed relative dimension.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Function Set

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Hom

end Hom

end AlgebraicGeometry.AlgebraicSpace
