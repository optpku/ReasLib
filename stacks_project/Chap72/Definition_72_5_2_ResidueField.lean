/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import stacks_project.Chap68.Definition_68_22_1_GenericPoints
public import stacks_project.Chap68.Lemma_68_11_3
public import stacks_project.Chap72.Definition_72_4_1_Integral

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.GenericPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidueField.Degree

/-!
# Compatibility for residue-field maps and degrees

The residue-field homomorphism name remains available for source consumers,
while the generic-point facts and residue-degree API use shared owners.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Hom

open FieldValuedPoint

end Hom

end AlgebraicGeometry.AlgebraicSpace
