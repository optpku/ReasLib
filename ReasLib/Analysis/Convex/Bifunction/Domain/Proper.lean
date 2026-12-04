module

public import ReasLib.Analysis.Convex.Bifunction.Domain

@[expose] public section

namespace Bifunction

/-- The first coordinate domain of a proper saddle kernel is nonempty. -/
theorem saddleFirstDomain_nonempty {U X : Type*} (K : U → X → EReal)
    (hK : IsProperSaddleFunction K) : (saddleFirstDomain K).Nonempty := by
  obtain ⟨⟨u, x⟩, hux⟩ := Set.nonempty_iff_ne_empty.mpr hK
  exact ⟨u, (Set.mem_prod.mp hux).1⟩

/-- The second coordinate domain of a proper saddle kernel is nonempty. -/
theorem saddleSecondDomain_nonempty {U X : Type*} (K : U → X → EReal)
    (hK : IsProperSaddleFunction K) : (saddleSecondDomain K).Nonempty := by
  obtain ⟨⟨u, x⟩, hux⟩ := Set.nonempty_iff_ne_empty.mpr hK
  exact ⟨x, (Set.mem_prod.mp hux).2⟩

end Bifunction
