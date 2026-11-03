/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Injective
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Injective
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open ComplexShape

noncomputable section

universe u

/- Lemma 59.99.1 (1): inverse image from the big étale site to `Tₑₜ` along an arbitrary scheme
morphism preserves injective abelian sheaves. -/

/- Lemma 59.99.1 (2): restriction from the big étale site to `Sₑₜ` preserves injective abelian
sheaves. -/

/- Lemma 59.99.1 (3): inverse image from the big étale site to `Tₑₜ` along an arbitrary scheme
morphism preserves K-injective cochain complexes of abelian sheaves. -/

/- Lemma 59.99.1 (4): restriction from the big étale site to `Sₑₜ` preserves K-injective
cochain complexes of abelian sheaves. -/

/- The scalar-extension adjunction used by the `Spec ℤ` module counterexample. -/

/- Lemma 59.99.1 (5): for `S = Spec ℤ`, restriction from the big étale ringed topos to `Sₑₜ`
does not preserve injective module sheaves. -/

end

end
