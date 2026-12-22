/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PrincipalParts.FirstOrder
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.PrincipalParts.Construction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal

/-!
# The first principal-parts sequence on a ringed site

The topology-independent sequence is constructed in the presheaf owner.  This file sheafifies
that presentation and, when the canonical monoidal comparison is available, transports its left
term to the ambient tensor product `Ω(phi) ⊗ F`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.PrincipalParts.FirstOrder

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O₁ O₂ : Sheaf J CommRingCat.{max u v}}

namespace Presentation

/-- The cotangent tensor presheaf whose sheafification presents the left term of the first
principal-parts sequence. -/
noncomputable abbrev cotangentPresheaf (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) :
    PresheafOfModules (Sheaf.ringSheafOfComm O₂).obj :=
  PresheafOfModules.PrincipalParts.FirstOrder.cotangent phi.hom F.val

/-- The sheafification of the objectwise cotangent tensor presentation. -/
noncomputable abbrev cotangent (phi : O₁ ⟶ O₂)
    (F : ringedSiteModuleCategory J O₂) : ringedSiteModuleCategory J O₂ :=
  (moduleSheafification O₂).obj (cotangentPresheaf phi F)

end Presentation

namespace Presentation

section PresentationFunctoriality

variable {F G H : ringedSiteModuleCategory J O₂}

/-- The sheafified morphism on cotangent presentations induced by a module-sheaf morphism. -/
noncomputable abbrev cotangentMap (phi : O₁ ⟶ O₂) (alpha : F ⟶ G) :
    cotangent phi F ⟶ cotangent phi G :=
  (moduleSheafification O₂).map
    (PresheafOfModules.PrincipalParts.FirstOrder.cotangentMap phi.hom alpha.val)

end PresentationFunctoriality

end Presentation

section CanonicalTensor

section Functoriality

variable {F G H : ringedSiteModuleCategory J O₂}

namespace CotangentComparison

end CotangentComparison

namespace SequenceComparison

end SequenceComparison

end Functoriality

end CanonicalTensor

end SheafOfModules.RingedSite.PrincipalParts.FirstOrder
