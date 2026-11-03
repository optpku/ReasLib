/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/- Lemma 29.21.2 (1): a morphism of schemes is locally of finite presentation if and only if
every map on sections induced by compatible affine opens is of finite presentation. -/
@[stacks 01TQ] #check
  (AlgebraicGeometry.locallyOfFinitePresentation_iff :
    ∀ {X S : Scheme.{u}} (f : X ⟶ S),
      LocallyOfFinitePresentation f ↔
        ∀ {V : S.Opens}, IsAffineOpen V →
          ∀ {U : X.Opens}, IsAffineOpen U → ∀ e : U ≤ f ⁻¹ᵁ V,
            RingHom.FinitePresentation (f.appLE V U e).hom)

/- Lemma 29.21.2 (2): a morphism of schemes is locally of finite presentation if and only if
the target has an open cover whose pullbacks have open covers by locally finitely presented
morphisms. -/

/- Lemma 29.21.2 (3): a morphism of schemes is locally of finite presentation if and only if
the target has an affine open cover whose pullbacks have affine open covers on which every
induced map on global sections is of finite presentation. -/

/- Lemma 29.21.2 (4): restricting a locally finitely presented morphism to arbitrary compatible
open subschemes preserves local finite presentation. -/
@[stacks 01TQ] #check
  (AlgebraicGeometry.instLocallyOfFinitePresentationResLE :
    ∀ {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens) (V : S.Opens)
      (e : U ≤ f ⁻¹ᵁ V) [LocallyOfFinitePresentation f],
        LocallyOfFinitePresentation (f.resLE V U e))

end AlgebraicGeometry
