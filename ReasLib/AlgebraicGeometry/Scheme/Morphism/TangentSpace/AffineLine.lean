/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.EmbeddingDimension
public import ReasLib.AlgebraicGeometry.Scheme.Variety.AffinePresentation

/-!
# Residue fields of the affine line

For a point of the affine line over a field, the structure morphism to the spectrum of the
base field induces an algebra structure on the point's residue field. The instance in this
file supplies that scalar action for constructions involving the affine line.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

/-- Residue fields of the affine line over a field `k` are canonically `k`-algebras
via the structure morphism `affineSpaceOverFieldHom k 1`. -/
noncomputable instance instAlgebraResidueFieldAffineLine
    (x : AffineSpaceOverField k 1) :
    Algebra k ((AffineSpaceOverField k 1).residueField x) :=
  ResidueField.algebraOfSpec (affineSpaceOverFieldHom k 1) x

end AlgebraicGeometry
