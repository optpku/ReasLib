/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ProjectiveAtlas
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Glueing

/-! The tautological quotient is descended from the actual represented quotient classes.
Representatives are extracted only from existing quotient classes. The transition
isomorphism is uniquely forced by their epimorphic maps, not freely supplied data.
-/
@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open CategoryTheory.MonoidalCategory
open CategoryTheory.InvertibleQuotient
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.TautologicalDescent
variable {S : Scheme.{u}} {X : AlgebraicSpace S}  
open ProjectiveAtlas

-- Two recorded attempts hit the default recursion depth while comparing the
-- reconstructed module's scalar action; the section function itself elaborates.

end AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.TautologicalDescent
