/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Cover
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u v w

/- Lemma 29.25.3 (1): a scheme morphism is flat exactly when every compatible pair of affine
opens induces a flat map from the target section ring to the source section ring. -/

/- Compatible open covers detect flatness of a scheme morphism. -/

/- Compatible affine open covers whose induced section-ring maps are flat detect flatness. -/

/- Restricting a flat morphism to arbitrary compatible source and target opens preserves
flatness. -/
#check
  (AlgebraicGeometry.IsZariskiLocalAtSource.resLE
      (P := @AlgebraicGeometry.Flat) :
    ∀ {X S : Scheme.{u}} {f : X ⟶ S} {V : S.Opens} {U : X.Opens}
      (e : U ≤ f ⁻¹ᵁ V),
      Flat f → Flat (f.resLE V U e))
