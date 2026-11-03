/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Topos
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Crystalline

universe u

variable {p : ℕ} [Fact p.Prime]
variable (B : AlgebraicGeometry.Scheme.Crystalline.Base.{u} p)

/- Lemma 60.9.2 (1): the inclusion of the small crystalline site into the big crystalline site. -/

/- Lemma 60.9.2 (2): the inclusion preserves finite nonempty limits. -/

/- Lemma 60.9.2 (3): the inclusion is fully faithful. -/

/- Lemma 60.9.2 (4): the inclusion is continuous for the crystalline topologies. -/

/- Lemma 60.9.2 (5): the inclusion is cocontinuous for the crystalline topologies. -/

/- Lemma 60.9.2 (6): the inclusion induces a morphism from the small crystalline topos to the big one. -/

/- Lemma 60.9.2 (7): the continuous sheaf adjunction induces the reverse geometric morphism. -/

/- Lemma 60.9.2 (8): the composite inverse image is naturally isomorphic to the identity on the small topos. -/

/- Lemma 60.9.2 (9): the reverse direct image is naturally isomorphic to the inclusion-induced inverse image. -/

