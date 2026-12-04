/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.StalkGaloisAction
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.ResidueGalois
public import Mathlib.CategoryTheory.Action.Continuous
public import ReasLib.CategoryTheory.Action.Continuous
public import Mathlib.FieldTheory.Galois.Profinite

/-!
# Separable-closure points for étale stalks over a field

For a geometric point of `Spec K`, `residueFieldOf` names the residue field
at its image. The map `geometricPointHom` takes the spectrum of the embedded
separable closure of that residue field to `Spec K` via the residue-field
point. This supplies the geometric point used to consider étale stalks over
the separable closure.
-/

open CategoryTheory Opposite
open AlgebraicGeometry

@[expose] public section

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale

/-- The residue field of the image of a geometric point of a field spectrum. -/
abbrev residueFieldOf (K : Type u) [Field K] (s : GeometricPoint (Spec (.of K))) :
    Type u :=
  (Spec (.of K)).residueField s.toFieldValuedPoint.image

/-- The point of a field spectrum defined by the embedded separable closure of its residue field. -/
def geometricPointHom (K : Type u) [Field K] (s : GeometricPoint (Spec (.of K))) :
    Spec (.of s.separableClosure) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap (residueFieldOf K s) s.separableClosure)) ≫
    (Spec (.of K)).fromSpecResidueField s.toFieldValuedPoint.image

end AlgebraicGeometry.Scheme.Etale
