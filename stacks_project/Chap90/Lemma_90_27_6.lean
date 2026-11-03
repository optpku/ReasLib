/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Groupoid.MinimalVersal
import StacksCheckRecall

open CategoryTheory CompleteLocalAlgCat ArtinianLocalAlgCat
open CofiberedCategoryOver.Groupoids Functor
open CategoryTheory.GroupoidInFunctors
open scoped BasedFunctor

universe u

/- Lemma 90.27.6. A deformation category with finite-dimensional tangent and
infinitesimal-automorphism spaces has a minimal versal formal object whose
kernel-pair groupoid is minimal, smooth, and prorepresentable and whose canonical
quotient map is an equivalence. -/

