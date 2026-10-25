module

public import ReasLib.Analysis.Convex.NegativeRpow
public import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1

@[expose] public section

#check (negative_rpow_extension : ℝ → ℝ → EReal)

#check (negative_rpow_extension_of_nonneg : ∀ (p x : ℝ) (hx : 0 ≤ x),
    negative_rpow_extension p x = ((-(x ^ p) / p : ℝ) : EReal))

#check (negative_rpow_extension_of_neg : ∀ (p x : ℝ) (hx : x < 0),
    negative_rpow_extension p x = ⊤)

#check (negativeRpowExtensionPairingRange_eq_insertBotImage : ∀ (p y : ℝ),
    Set.range
        (fun x : ℝ ↦ (((InnerProductSpace.toDualMap ℝ ℝ y) x : ℝ) : EReal) -
          negative_rpow_extension p x) =
      insert ⊥ ((fun x : ℝ ↦ ((x * y + x ^ p / p : ℝ) : EReal)) '' Set.Ici (0 : ℝ)))

#check (negative_rpow_extension_conjugate_eq_sSup_Ici : ∀ (p y : ℝ),
    (negative_rpow_extension p)∗ y =
      sSup ((fun x : ℝ ↦ ((x * y + x ^ p / p : ℝ) : EReal)) '' Set.Ici (0 : ℝ)))

#check (negativeRpowObjectiveAboveAnyReal_of_nonneg : ∀ (p y : ℝ) (hp0 : 0 < p) (hy0 : 0 ≤ y),
    ∀ z : ℝ, ∃ x ∈ Set.Ici (0 : ℝ), z < x * y + x ^ p / p)

#check (negativeRpowCriticalPoint_mem_and_eval : ∀ (p y : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hy : y < 0),
    let x0 := (-y) ^ (1 / (p - 1))
    x0 ∈ Set.Ici (0 : ℝ) ∧
      x0 * y + x0 ^ p / p = -((-y) ^ (p / (p - 1))) / (p / (p - 1)))

#check (negativeRpowObjective_le_criticalValue_of_neg : ∀ (p y x : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hy : y < 0) (hx : x ∈ Set.Ici (0 : ℝ)),
    x * y + x ^ p / p ≤ -((-y) ^ (p / (p - 1))) / (p / (p - 1)))

/- Proposition 4.11: for `0 < p < 1`, the Fenchel conjugate of the negative-power
extension is `-(-y)^q / q` for `y < 0` and `⊤` otherwise, where `q = p / (p - 1)`. -/
#check (negative_rpow_extension_conjugate_eq : ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (y : ℝ),
    (negative_rpow_extension p)∗ y =
      if y < 0 then ((-((-y) ^ (p / (p - 1))) / (p / (p - 1)) : ℝ) : EReal) else ⊤)
