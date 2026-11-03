/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.StalkGaloisSet

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale

@[expose] public section

universe u

#check (AlgebraicGeometry.Scheme.Etale.residueFieldOf :
  ∀ (K : Type u) [Field K] (s : GeometricPoint (Spec (.of K))), Type u)

#check (AlgebraicGeometry.Scheme.Etale.geometricPointHom :
  ∀ (K : Type u) [Field K] (s : GeometricPoint (Spec (.of K))),
    Spec (.of s.separableClosure) ⟶ Spec (.of K))

