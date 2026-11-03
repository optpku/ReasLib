/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.ProjectiveAmplitude

@[expose] public section

/-!
# Definition 15.69.1: projective amplitude

@stack 0A5N
-/

/- Definition 15.69.1 (0A5N): finite projective dimension and projective amplitude in a fixed
interval are owned by the reusable derived-category projective-amplitude API. -/
@[stacks 0A5N "(1), finite projective dimension"]
#check @CategoryTheory.HasFiniteProjectiveDimension

@[stacks 0A5N "(2), projective amplitude"]
#check @CategoryTheory.HasProjectiveAmplitudeIn

/- The abstract owner works for every abelian category with a derived category. -/
@[stacks 0A5N "abstract projective amplitude"]
#check @CategoryTheory.DerivedCategory.HasProjectiveAmplitudeIn

@[stacks 0A5N "abstract finite projective dimension"]
#check @CategoryTheory.DerivedCategory.HasFiniteProjectiveDimension

/- The bundled representative carries its support bounds and termwise projectivity as reusable
instances, avoiding chapter-local instance reconstruction. -/
@[stacks 0A5N "bundled projective representative"]
#check @CochainComplex.ProjectiveIn

