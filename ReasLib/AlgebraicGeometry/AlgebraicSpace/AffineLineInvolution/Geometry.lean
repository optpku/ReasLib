/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.UniversalHomeomorphism
public import ReasLib.AlgebraicGeometry.AffineSpace.SquareMap
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution.SquareMorphism
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField
public import ReasLib.Topology.KrullDimension.Local
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Geometry of the affine-line involution quotient

Geometric properties of the punctured-negation quotient, its atlas topology, and
rational-function pullback along squaring and negation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution

/-- The affine line over `k` is an integral scheme. -/
instance instIsIntegral_cover (k : Type u) [Field k] :
    AlgebraicGeometry.IsIntegral (cover k).left := by
  change AlgebraicGeometry.IsIntegral
    (AffineSpace (ULift.{u} (Fin 1)) (Spec (CommRingCat.of k)))
  infer_instance

/-- The top open of the affine line is nonempty. -/
instance instNonempty_top_cover (k : Type u) [Field k] :
    Nonempty (⊤ : (cover k).left.Opens) :=
  ⟨⟨genericPoint (cover k).left, Set.mem_univ _⟩⟩

end AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution
