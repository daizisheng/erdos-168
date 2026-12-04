import G1.WordCounts

namespace Erdos168G1.Strip

def normalizeMask (a : Mask) : Mask := if a=0 then 1 else if a=3 then 2 else a

def asLetter (a : Mask) : Words.Letter :=
  if a=4 then .R else if a=2 ∨ a=3 then .M else .L

def bitValue (a : Mask) (i : Fin 3) : ℤ := if bit a i then 1 else 0

def columnSum (w : List Mask) (i : Fin 3) : ℤ := (w.map (fun a => bitValue a i)).sum

def ZeroFrom (a : Mask) : List Mask → Prop
  | [] => True
  | b::bs => ZeroStep a b ∧ ZeroFrom b bs

theorem normalize_singleton (a : Mask) (h : Small a) : Singleton (normalizeMask a) := by
  have hc : ∀ a : Mask, Small a → Singleton (normalizeMask a) := by decide
  exact hc a h

theorem normalize_step (a b : Mask) (ha : Small a) (h : ZeroStep a b) :
    Words.Step (asLetter a) (asLetter b) := by
  have hc : ∀ a b : Mask, Small a → ZeroStep a b →
      Words.Step (asLetter a) (asLetter b) := by decide
  exact hc a b ha h

theorem normalize_boundary (a : Mask) : bit (normalizeMask a) 2 = bit a 2 := by
  have hc : ∀ a : Mask, bit (normalizeMask a) 2 = bit a 2 := by decide
  exact hc a

theorem initial_bit_difference (a : Mask) (h : pop a+phi a=1) (i : Fin 3) :
    bitValue (normalizeMask a) i-bitValue a i = (if i.val=0 then (phi a : ℤ) else 0) := by
  have hc : ∀ a : Mask, pop a+phi a=1 → ∀ i : Fin 3,
      bitValue (normalizeMask a) i-bitValue a i = (if i.val=0 then (phi a : ℤ) else 0) := by decide
  exact hc a h i

theorem step_bit_difference (a b : Mask) (ha : Small a) (h : ZeroStep a b) (i : Fin 3) :
    bitValue (normalizeMask b) i-bitValue b i =
      (if i.val=0 then (phi b : ℤ)-(phi a : ℤ) else 0) := by
  have hc : ∀ a b : Mask, Small a → ZeroStep a b → ∀ i : Fin 3,
      bitValue (normalizeMask b) i-bitValue b i =
        (if i.val=0 then (phi b : ℤ)-(phi a : ℤ) else 0) := by decide
  exact hc a b ha h i

theorem normalized_valid (a : Mask) (bs : List Mask) (ha : Small a) (h : ZeroFrom a bs) :
    Words.Valid ((a::bs).map asLetter) := by
  induction bs generalizing a with
  | nil => trivial
  | cons b bs ih =>
    exact ⟨normalize_step a b ha h.1, ih b (zero_step_small a b ha h.1) h.2⟩

theorem tail_bit_difference (a : Mask) (bs : List Mask) (ha : Small a)
    (h : ZeroFrom a bs) (i : Fin 3) :
    columnSum (bs.map normalizeMask) i-columnSum bs i =
      (if i.val=0 then (phi (lastFrom a bs) : ℤ)-(phi a : ℤ) else 0) := by
  induction bs generalizing a with
  | nil => simp [columnSum,lastFrom]
  | cons b bs ih =>
    have hb := zero_step_small a b ha h.1
    have ht := ih b hb h.2
    have hs := step_bit_difference a b ha h.1 i
    simp only [List.map_cons,columnSum,List.map_map,List.sum_cons,lastFrom] at *
    split_ifs at * <;> omega

/-- The map 0↦L, LM↦M preserves every column count; a terminal empty
row adds precisely the one L that is removed from the actual cap. -/
theorem normalized_column_sum (a : Mask) (bs : List Mask)
    (hfirst : pop a+phi a=1) (h : ZeroFrom a bs) (i : Fin 3) :
    columnSum ((a::bs).map normalizeMask) i =
      columnSum (a::bs) i + (if i.val=0 then (phi (lastFrom a bs) : ℤ) else 0) := by
  have hs := initial_bit_difference a hfirst i
  have ht := tail_bit_difference a bs (initial_zero_small a hfirst) h i
  simp only [List.map_cons,columnSum,List.map_map,List.sum_cons] at *
  split_ifs at * <;> omega

theorem before_empty_is_M (a : Mask) (ha : Small a) (h : ZeroStep a 0) :
    asLetter a=Words.Letter.M := by
  have hc : ∀ a : Mask, Small a → ZeroStep a 0 → asLetter a=Words.Letter.M := by decide
  exact hc a ha h

theorem raw_singletons_of_no_ML (a : Mask) (bs : List Mask)
    (ha : Small a) (ha0 : a≠0) (ha3 : a≠3) (h : ZeroFrom a bs)
    (he : Words.edges .M .L ((a::bs).map asLetter)=0) :
    ∀ x∈a::bs, Singleton x := by
  induction bs generalizing a with
  | nil =>
    intro x hx
    have hx' : x=a := by simpa only [List.mem_singleton] using hx
    subst x
    rcases ha with h0 | h1 | h2 | h3 | h4
    · contradiction
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · contradiction
    · exact Or.inr (Or.inr h4)
  | cons b bs ih =>
    have hb := zero_step_small a b ha h.1
    have htail : Words.edges .M .L ((b::bs).map asLetter)=0 := by
      simp only [List.map_cons,Words.edges] at he ⊢
      omega
    have hb0 : b≠0 := by
      intro hb0
      subst b
      have hm := before_empty_is_M a ha h.1
      simp only [List.map_cons,Words.edges,hm] at he
      have hz : asLetter 0=Words.Letter.L := by decide
      rw [hz] at he
      simp at he
    have hb3 : b≠3 := by
      intro hb3
      subst b
      exact ha0 (double_prev a h.1)
    have ht := ih b hb hb0 hb3 h.2 htail
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      rcases ha with h0 | h1 | h2 | h3 | h4
      · contradiction
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · contradiction
      · exact Or.inr (Or.inr h4)
    · exact ht x hx

/-- The balance excludes empty and double masks in the ORIGINAL word,
not merely in some separately selected normalized cover. -/
theorem original_singletons_of_balance (a : Mask) (bs : List Mask)
    (hf : pop a+phi a=1) (h : ZeroFrom a bs)
    (hbalance : Words.count .L ((a::bs).map asLetter)+Words.last .R ((a::bs).map asLetter)=
      Words.count .R ((a::bs).map asLetter)) :
    ∀ x∈a::bs, Singleton x := by
  have ha := initial_zero_small a hf
  have hv := normalized_valid a bs ha h
  obtain ⟨he,hfirst⟩ := Words.balanced_no_ml _ hv hbalance
  have ha0 : a≠0 := by
    intro heq
    subst a
    have hz : asLetter 0=Words.Letter.L := by decide
    simp only [List.map_cons,Words.first,hz,ite_true] at hfirst
    omega
  have ha3 : a≠3 := by
    intro heq
    subst a
    have hv : pop 3+phi 3=2 := by decide
    omega
  exact raw_singletons_of_no_ML a bs ha ha0 ha3 h he

#print axioms normalized_valid
#print axioms normalized_column_sum
#print axioms original_singletons_of_balance
end Erdos168G1.Strip
