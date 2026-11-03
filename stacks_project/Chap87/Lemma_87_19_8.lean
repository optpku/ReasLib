/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalSpectrum.Representable
import StacksCheckRecall

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.CrossRefAttribute
public import stacks_project.Chap80.Definition_80_3_1_RelativelyRepresentable
public import stacks_project.Chap87.Definition_87_5_1_Taut
public import stacks_project.Chap87.Lemma_87_9_10_Map

/-!
# Morphisms of formal spectra representable by algebraic spaces

A continuous map of weakly admissible topological rings over a scheme `S`
induces a representable morphism of formal spectra if and only if it is taut.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AffineFormalAlgebraicSpace AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

/- Lemma 87.19.8: For a continuous map of weakly admissible topological rings
 over a scheme, representability of the induced formal-spectrum morphism by
 algebraic spaces, representability by schemes, and tautness are equivalent. -/

end AlgebraicGeometry.AffineFormalAlgebraicSpace
