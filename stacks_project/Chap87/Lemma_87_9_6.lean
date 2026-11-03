/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.McQuillan.Criteria
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.McQuillan.Classification
import StacksCheckRecall

/-!
# Lemma 87.9.6

The five McQuillan criteria, inverse-limit reconstruction, and classification
of representable thickenings by weak ideals of definition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry AlgebraicGeometry.ChosenBigFppfSite
open AlgebraicGeometry.AffineFormalAlgebraicSpace
open AlgebraicGeometry.IsAffineFormalAlgebraicSpace

noncomputable section

universe u

variable {S : Scheme.{u}}

/- Lemma 87.9.6: the five equivalent conditions, with the fixed-site size hypothesis. -/

variable {Λ : Type (u + 1)} [Preorder Λ] [IsDirected Λ (· ≤ ·)]

/- Lemma 87.9.6 (moreover): the actual inverse-limit ring is weakly admissible. -/

/- Lemma 87.9.6 (moreover): a small topological model of the limit ring realizes X. -/

variable 
   
  (B : Type u) [CommRing B] [TopologicalSpace B]
  [TopologicalRing.IsWeaklyAdmissibleRing B]
  (structureHom : Spec (.of B) ⟶ S)

/- Lemma 87.9.6 (moreover): every realizing ring is canonically the topological inverse limit. -/

variable (T : Over S)

/- Lemma 87.9.6 (moreover): representable thickenings correspond to unique weak ideals. -/

/- Lemma 87.9.6 (moreover): every weak ideal is realized by a representable thickening. -/

