/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AlternatingCech.Cohomology
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open HomologicalComplex HomologicalComplex₂ Opposite ComplexShape

open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 69.6.3: A surjective étale morphism of algebraic spaces gives a canonical
comparison from the alternating Čech complex to derived global sections. Its Ext
spectral sequence converges to sheaf cohomology. -/

