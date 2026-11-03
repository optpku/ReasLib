/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ConstantFiniteProjective
import StacksCheckRecall

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Sheaf
open AlgebraicGeometry
open DerivedCategory.TStructure

universe u v

/- Lemma 59.77.7: a connected scheme admits one finite-projective constant complex
on an étale covering for a constructible Tor-finite derived object with locally constant
cohomology. -/

