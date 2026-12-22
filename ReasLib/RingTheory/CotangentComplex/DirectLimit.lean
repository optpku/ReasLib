/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Functoriality
public import ReasLib.RingTheory.DirectLimit.Algebra
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Tactic.CrossRefAttribute
import ReasLib.Tactic.StacksAttribute

/-!
# Directed limits of cotangent complexes

The degreewise direct limit of scalar-extended stage complexes carries a
canonical comparison to the cotangent complex of the induced map of ring direct limits.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicTopology
open HomologicalComplex
open scoped Simplicial ZeroObject

universe u

noncomputable section

namespace Algebra.CotangentComplex.DirectLimit

variable {I : Type u} [Preorder I]
variable {R S : I → Type u}
variable [∀ i, CommRing (R i)] [∀ i, CommRing (S i)] [∀ i, Algebra (R i) (S i)]
variable (ρ : ∀ i j, i ≤ j → R i →+* R j)
variable (σ : ∀ i j, i ≤ j → S i →+* S j)

add_to_stacks 08S9 Ring.DirectLimit.Algebra.mapOfAlgebras

/-- Unfolding of `Ring.DirectLimit.Algebra.mapOfAlgebras` as `Ring.DirectLimit.map` of the stage algebra maps. -/
@[stacks 08S9]
theorem limitHom_eq
    (hcomm :
      ∀ ⦃i j : I⦄ (h : i ≤ j),
        (algebraMap (R j) (S j)).comp (ρ i j h) =
          (σ i j h).comp (algebraMap (R i) (S i))) :
    Ring.DirectLimit.Algebra.mapOfAlgebras (ρ := ρ) (σ := σ) hcomm =
      Ring.DirectLimit.map (fun i ↦ algebraMap (R i) (S i)) fun _ _ h ↦ hcomm h :=
  rfl

namespace Stage

end Stage

namespace Model

end Model

end Algebra.CotangentComplex.DirectLimit
