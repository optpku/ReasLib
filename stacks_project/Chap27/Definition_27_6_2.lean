/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.Graded

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open SheafOfModules.RingedSite
open TopologicalSpace

noncomputable section

universe u

/- Complete migration checks for the graded-algebra, cone, and vector-bundle API used by
the source-facing specification. -/
#check
  (AlgebraicGeometry.Scheme.GradedQcAlgebra :
    ∀ S : AlgebraicGeometry.Scheme.{u}, Type (u + 1))

#check
  (AlgebraicGeometry.Scheme.ConeOver :
    ∀ S : AlgebraicGeometry.Scheme.{u}, Type (u + 1))

#check
  (AlgebraicGeometry.Scheme.ConeHom :
    ∀ (S : AlgebraicGeometry.Scheme.{u})
      (X X' : AlgebraicGeometry.Scheme.ConeOver S), Type u)

/- Definition 27.6.2: a vector bundle over `S` is an affine scheme over `S` whose actual
pushforward structure algebra is nonnegatively graded, has degree zero `𝒪_S`, and has
canonical multiplication-induced isomorphisms `Sym^n(𝒜₁) ⟶ 𝒜_n` in every degree. -/

/- The expanded specification exposes the affine projection, graded pushforward algebra,
degree-zero identification, and symmetric-power isomorphisms of a vector bundle. -/

/- A morphism of vector bundles over `S` lies over `S`, and the induced contravariant pullback
on the actual pushforward algebras preserves their chosen gradings. -/

