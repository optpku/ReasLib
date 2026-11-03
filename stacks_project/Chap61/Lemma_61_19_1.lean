/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProEtalePullback
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale.SmallToBig
open scoped MorphismOfTopoiIn

universe u

variable {X : Scheme.{u}}
variable [∀ Y : Scheme.{u}, HasSheafify Y.smallEtaleTopology (Type (u + 1))]
variable [∀ (Y Z : Scheme.{u}) (f : Y ⟶ Z),
  ∀ P : Z.Etaleᵒᵖ ⥤ Type (u + 1),
    (smallEtalePullback f).op.HasLeftKanExtension P]
variable [∀ P : X.Etaleᵒᵖ ⥤ Type (u + 1),
  (etaleToProEt X).op.HasLeftKanExtension P]
variable [HasWeakSheafify (ProEt.topology X) (Type (u + 1))]

/- Lemma 61.19.1 (1): global sections of small étale inverse images form a
sheaf on the small pro-étale site. -/

/- Lemma 61.19.1 (2): the formula sheaf is isomorphic to comparison inverse
image. -/

variable {Y : Scheme.{u}} (f : Y ⟶ X) [WeaklyEtale f]
variable (F : Sheaf X.smallEtaleTopology (Type (u + 1)))

