/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.IntegralEmbedding
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Etale

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- Small-étale pushforward of sheaves of sets along a morphism of schemes. -/
noncomputable abbrev smallEtalePushforwardType {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Sheaf X.smallEtaleTopology (Type u) ⥤ Sheaf Y.smallEtaleTopology (Type u) :=
  Scheme.smallEtaleDirectImage.{u,u} f

end AlgebraicGeometry.Scheme.Etale

/- Proposition 59.47.1 (1): small-étale direct image of sets is full. -/

/- Proposition 59.47.1 (2): small-étale direct image of sets is faithful. -/

/- Proposition 59.47.1 (3): the set-valued essential image is terminal off the image. -/

/- Proposition 59.47.1 (4): set-valued inverse image is a left inverse to direct image. -/

/- Proposition 59.47.1 (5): small-étale direct image of abelian sheaves is full. -/

/- Proposition 59.47.1 (6): small-étale direct image of abelian sheaves is faithful. -/

/- Proposition 59.47.1 (7): the abelian essential image consists of sheaves supported
inside the image. -/

/- Proposition 59.47.1 (8): abelian inverse image is a left inverse to direct image. -/

