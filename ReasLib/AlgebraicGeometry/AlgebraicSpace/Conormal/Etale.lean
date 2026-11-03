/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme

/-!
# Étale base change of conormal sheaves

Canonical comparison and naturality of the conormal sheaf of an immersion along
étale scheme charts, with the induced maps between coborder opens.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Conormal

variable {S : Scheme.{u}} {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsImmersion i]
variable {U : Over S} (φ : ofOver U ⟶ X) [Etale φ]

/-- The fibre product `Z_U = U ×_X Z`, realised as `pullback i φ`. -/
noncomputable abbrev space : AlgebraicSpace S :=
  pullback i φ

/-- The projection `Z_U ⟶ U`, a locally closed immersion. -/
noncomputable abbrev ι : space i φ ⟶ ofOver U :=
  pullback.snd i φ

/-- The projection `Z_U ⟶ Z` along which `C_{Z/X}` is restricted to `Z_U`. -/
noncomputable abbrev toZ : space i φ ⟶ Z :=
  pullback.fst i φ

/-- The morphism `Z_U ⟶ Z_V` induced by a morphism of étale charts. -/
noncomputable def spaceMap {V : Over S} (ψ : ofOver V ⟶ X) [Etale ψ] (f : ofOver U ⟶ ofOver V)
    (hf : f ≫ ψ = φ) : space i φ ⟶ space i ψ :=
  pullback.map i φ i ψ (𝟙 Z) f (𝟙 X)
    ((Category.comp_id i).trans (Category.id_comp i).symm)
    ((Category.comp_id φ).trans hf.symm)

end AlgebraicGeometry.AlgebraicSpace.Hom.Conormal
