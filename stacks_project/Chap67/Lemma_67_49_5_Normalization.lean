/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.Absolute

/-!
Compatibility surface for the absolute-normalization construction.  The
mathematical declarations are owned by the reusable ReasLib modules; this
source-side module keeps the historical names available to chapter imports.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.AlgebraicSpace

export AlgebraicGeometry.Scheme.Normalization
  (  
    
   genericPointSpectrumCoproductMap genericPointSpectrumCoproductMap_eq

    )

export AlgebraicGeometry.Scheme.FppfSheafification
  (PresentedAlgebra presentedRing presentedRing_eq presentedSpec presentedSpec_eq
   presentedRingHomFromGamma presentedToGamma presentedHom presentedHom_eq
   presentedOver presentedOverHom  
    FppfMatching   

     )

/- The normalization map remains a real typed compatibility check for chapter users. -/

namespace PresentedAlgebra
export AlgebraicGeometry.Scheme.FppfSheafification.PresentedAlgebra (trivial map)
end PresentedAlgebra

namespace FppfMatching
export AlgebraicGeometry.Scheme.FppfSheafification.FppfMatching
  (restrictPieces mem_restrictPieces restrictIsAffine restrictPiece restrictPiece_mem
   restrictLE restrictPiece_map   trivialPieces trivialPieces_isAffine
    Agree    arrow  )
end FppfMatching

end AlgebraicGeometry.AlgebraicSpace
