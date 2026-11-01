module

public import ReasLib.Optimization.Proximal.Operators.HardThresholding

@[expose] public section

@[inherit_doc] notation "𝓗[" a "]" => hard_thresholding a

#check (hard_thresholding :
  ∀ {α : Type*} [AddGroup α] [LinearOrder α], α → α → Set α)

/- Definition 6.4: evaluating the hard-thresholding operator gives its defining three-branch
set-valued formula. -/
#check (hard_thresholding_apply :
  ∀ {α : Type*} [AddGroup α] [LinearOrder α] (a s : α),
    𝓗[a] s = if |s| < a then {0} else if a < |s| then {s} else {0, s})

#check (hard_thresholding_of_abs_lt :
  ∀ {α : Type*} [AddGroup α] [LinearOrder α] {a s : α},
    |s| < a → 𝓗[a] s = {0})

#check (hard_thresholding_of_lt_abs :
  ∀ {α : Type*} [AddGroup α] [LinearOrder α] {a s : α},
    a < |s| → 𝓗[a] s = {s})

#check (hard_thresholding_of_abs_eq :
  ∀ {α : Type*} [AddGroup α] [LinearOrder α] {a s : α},
    |s| = a → 𝓗[a] s = {0, s})

end
