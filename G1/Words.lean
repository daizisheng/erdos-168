import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import G1.Staircase

/-! Modules merged into one file (to cut import overhead): StripLocal, WordCounts, StripNormalization, StripCaps, NormalizedCap, BlockGrammar, PartialBlockGrammar, PeriodicWords, WordPositions, HorizontalGrammar, VerticalLanguage, OneSwitchTail. -/

-- ===== G1.StripLocal =====
section
/-! All local strip facts are kernel-reduced exhaustive propositions on
three bits. There is no external solver, oracle, or native_decide axiom. -/
namespace Erdos168G1.Strip

abbrev Mask := Fin 8
def bit (a : Mask) (i : ℕ) : Bool := a.val.testBit i
def pop (a : Mask) : ℕ :=
  (if bit a 0 then 1 else 0) + (if bit a 1 then 1 else 0) + (if bit a 2 then 1 else 0)
def phi (a : Mask) : ℕ := if a = 0 then 1 else 0
def Legal (a b : Mask) : Prop :=
  (bit a 0 = true ∨ bit a 1 = true ∨ bit b 0 = true) ∧
  (bit a 1 = true ∨ bit a 2 = true ∨ bit b 1 = true)
instance (a b : Mask) : Decidable (Legal a b) := inferInstanceAs (Decidable (_ ∧ _))

def ZeroStep (a b : Mask) : Prop := Legal a b ∧ pop b + phi b = 1 + phi a
instance (a b : Mask) : Decidable (ZeroStep a b) := inferInstanceAs (Decidable (_ ∧ _))

def Small (a : Mask) : Prop := a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4
instance (a : Mask) : Decidable (Small a) := inferInstanceAs (Decidable (_ ∨ _))
def Singleton (a : Mask) : Prop := a = 1 ∨ a = 2 ∨ a = 4
instance (a : Mask) : Decidable (Singleton a) := inferInstanceAs (Decidable (_ ∨ _))

theorem initial_charge (a : Mask) : 1 ≤ pop a + phi a := by
  have h : ∀ a : Mask, 1 ≤ pop a + phi a := by decide
  exact h a

theorem transition_charge (a b : Mask) (h : Legal a b) :
    1 + phi a ≤ pop b + phi b := by
  have h' : ∀ a b : Mask, Legal a b → 1 + phi a ≤ pop b + phi b := by decide
  exact h' a b h

theorem initial_zero_small (a : Mask) (h : pop a + phi a = 1) : Small a := by
  have h' : ∀ a : Mask, pop a + phi a = 1 → Small a := by decide
  exact h' a h

theorem zero_step_small (a b : Mask) (h : Small a) (hs : ZeroStep a b) : Small b := by
  have h' : ∀ a b : Mask, Small a → ZeroStep a b → Small b := by decide
  exact h' a b h hs

theorem double_prev (a : Mask) (h : ZeroStep a 3) : a = 0 := by
  have h' : ∀ a : Mask, ZeroStep a 3 → a = 0 := by decide
  exact h' a h

def stepCharge (a b : Mask) : ℤ := (pop b : ℤ) - 1 + phi b - phi a
def firstCharge (a : Mask) : ℤ := (pop a : ℤ) - 1 + phi a

theorem stepCharge_nonneg (a b : Mask) (h : Legal a b) : 0 ≤ stepCharge a b := by
  have := transition_charge a b h
  unfold stepCharge
  omega

theorem firstCharge_nonneg (a : Mask) : 0 ≤ firstCharge a := by
  have := initial_charge a
  unfold firstCharge
  omega

def chargesFrom (a : Mask) : List Mask → ℤ
  | [] => 0
  | b :: bs => stepCharge a b + chargesFrom b bs

def lastFrom (a : Mask) : List Mask → Mask
  | [] => a
  | b :: bs => lastFrom b bs

def LegalFrom (a : Mask) : List Mask → Prop
  | [] => True
  | b :: bs => Legal a b ∧ LegalFrom b bs

theorem chargesFrom_nonneg (a : Mask) (bs : List Mask) (h : LegalFrom a bs) :
    0 ≤ chargesFrom a bs := by
  induction bs generalizing a with
  | nil => simp [chargesFrom]
  | cons b bs ih =>
    have hstep := stepCharge_nonneg a b h.1
    have htail := ih b h.2
    simp only [chargesFrom]
    omega

theorem telescoping (a : Mask) (bs : List Mask) :
    (pop a : ℤ) + (bs.map (fun b => (pop b : ℤ))).sum - (bs.length+1) =
    firstCharge a + chargesFrom a bs - phi (lastFrom a bs) := by
  induction bs generalizing a with
  | nil => simp [firstCharge, chargesFrom, lastFrom]
  | cons b bs ih =>
    have ht := ih b
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      chargesFrom, lastFrom, firstCharge, stepCharge] at *
    push_cast
    omega

theorem full_rows_lower (a : Mask) (bs : List Mask) (h : LegalFrom a bs) :
    (bs.length + 1 : ℤ) ≤ (pop a : ℤ) + (bs.map (fun b => (pop b : ℤ))).sum +
      phi (lastFrom a bs) := by
  have := telescoping a bs
  have := firstCharge_nonneg a
  have := chargesFrom_nonneg a bs h
  omega

#print axioms full_rows_lower
end Erdos168G1.Strip
end

-- ===== G1.WordCounts =====
section
namespace Erdos168G1.Words

inductive Letter | L | M | R deriving DecidableEq, Repr
open Letter

def Step (a b : Letter) : Prop :=
  (a=L ∧ b=M) ∨ a=M ∨ (a=R ∧ b=L)
instance (a b : Letter) : Decidable (Step a b) := inferInstanceAs (Decidable (_ ∨ _))

def Valid : List Letter → Prop
  | [] => True
  | [_] => True
  | a::b::ws => Step a b ∧ Valid (b::ws)

def count (a : Letter) : List Letter → ℕ
  | [] => 0
  | b::ws => (if a=b then 1 else 0) + count a ws

def edges (a b : Letter) : List Letter → ℕ
  | [] => 0
  | [_] => 0
  | c::d::ws => (if a=c ∧ b=d then 1 else 0) + edges a b (d::ws)

def first (a : Letter) : List Letter → ℕ
  | [] => 0
  | b::_ => if a=b then 1 else 0

def last (a : Letter) : List Letter → ℕ
  | [] => 0
  | [b] => if a=b then 1 else 0
  | _::b::ws => last a (b::ws)

theorem lr_identity (w : List Letter) (h : Valid w) :
    count L w + last R w = count R w + edges M L w + first L w := by
  induction w with
  | nil => simp [count,last,edges,first]
  | cons a ws ih =>
    cases ws with
    | nil => cases a <;> decide
    | cons b bs =>
      have ht := ih h.2
      have hs := h.1
      cases a <;> cases b <;>
        simp only [Step, Letter.noConfusion, and_true, and_false, or_true, or_false,
          false_or, true_or, true_and, false_and] at hs <;>
        simp_all [count,last,edges,first] <;> omega

theorem lm_identity (w : List Letter) (h : Valid w) :
    count M w + last L w = count L w + edges M M w + first M w := by
  induction w with
  | nil => simp [count,last,edges,first]
  | cons a ws ih =>
    cases ws with
    | nil => cases a <;> decide
    | cons b bs =>
      have ht := ih h.2
      have hs := h.1
      cases a <;> cases b <;>
        simp only [Step, Letter.noConfusion, and_true, and_false, or_true, or_false,
          false_or, true_or, true_and, false_and] at hs <;>
        simp_all [count,last,edges,first] <;> omega

/-- The balance used in paper §§4,8–10 forbids BOTH an initial L and any M→L. -/
theorem balanced_no_ml (w : List Letter) (h : Valid w)
    (hc : count L w + last R w = count R w) :
    edges M L w = 0 ∧ first L w = 0 := by
  have := lr_identity w h
  omega

theorem total_count (w : List Letter) : count L w + count M w + count R w = w.length := by
  induction w with
  | nil => rfl
  | cons a ws ih => cases a <;> simp_all [count] <;> omega

#print axioms lr_identity
#print axioms balanced_no_ml
end Erdos168G1.Words
end

-- ===== G1.StripNormalization =====
section
namespace Erdos168G1.Strip

def normalizeMask (a : Mask) : Mask := if a=0 then 1 else if a=3 then 2 else a

def asLetter (a : Mask) : Words.Letter :=
  if a=4 then .R else if a=2 ∨ a=3 then .M else .L

def bitValue (a : Mask) (i : Fin 3) : ℤ := if bit a i then 1 else 0

def columnSum (w : List Mask) (i : Fin 3) : ℤ := (w.map (fun a => bitValue a i)).sum

def ZeroFrom (a : Mask) : List Mask → Prop
  | [] => True
  | b::bs => ZeroStep a b ∧ ZeroFrom b bs

theorem normalize_step (a b : Mask) (ha : Small a) (h : ZeroStep a b) :
    Words.Step (asLetter a) (asLetter b) := by
  have hc : ∀ a b : Mask, Small a → ZeroStep a b →
      Words.Step (asLetter a) (asLetter b) := by decide
  exact hc a b ha h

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
end

-- ===== G1.StripCaps =====
section
namespace Erdos168G1.Strip

/-- Paper §5, the four cap types. The excess lengths `(η₀,η₁,η₂)` are
`A = (2,1,0)`, `B = (1,0,0)`, `C = (1,1,0)`, `H = (3,2,0)`. -/
inductive CapKind | A | B | C | H deriving DecidableEq, Fintype
abbrev CapMask := Fin 32
def cb (c : CapMask) (i : ℕ) : Bool := c.val.testBit i
def cv (c : CapMask) (i : ℕ) : ℕ := if cb c i then 1 else 0
def capCost (c : CapMask) : ℕ := cv c 0+cv c 1+cv c 2+cv c 3+cv c 4
def capFirst (c : CapMask) : ℕ := cv c 0+cv c 2+cv c 4
def capSecond (c : CapMask) : ℕ := cv c 1+cv c 3
def capAllowed : CapKind → ℕ
  | .A => 7 | .B => 1 | .C => 3 | .H => 31
/-- The offset `o` of the cap type. -/
def capOffset : CapKind → ℕ
  | .B | .C => 0 | _ => 1

/-- Five positions are (0,0),(1,0),(0,1),(1,1),(0,2)
relative to the cap origin (lane, layer - m). Missing positions MUST be unselected.
The conjuncts are the cap corners `K(0,m-1)`, `K(1,m-1)` and the corners inside the cap,
`K(0,m)` (types A, H) and `K(0,m+1)` (type H). -/
def CapLegal (kind : CapKind) (a : Mask) (c : CapMask) : Prop :=
  c.val &&& capAllowed kind = c.val ∧
  (bit a 0=true ∨ bit a 1=true ∨ cb c 0=true) ∧
  (kind=.B ∨ bit a 1=true ∨ bit a 2=true ∨ cb c 1=true) ∧
  (kind=.B ∨ kind=.C ∨ cb c 0=true ∨ cb c 1=true ∨ cb c 2=true) ∧
  (kind≠.H ∨ cb c 2=true ∨ cb c 3=true ∨ cb c 4=true)
instance (kind : CapKind) (a : Mask) (c : CapMask) : Decidable (CapLegal kind a c) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem cap_bound (kind : CapKind) (a : Mask) (c : CapMask) (h : CapLegal kind a c) :
    capOffset kind+phi a≤capCost c := by
  have hc : ∀ kind a c, CapLegal kind a c → capOffset kind+phi a≤capCost c := by decide +kernel
  exact hc kind a c h

/-- Full strip bound including every allowed cap type, for arbitrary length. -/
theorem capped_strip_lower (a : Mask) (bs : List Mask) (kind : CapKind) (cap : CapMask)
    (hrows : LegalFrom a bs) (hcap : CapLegal kind (lastFrom a bs) cap) :
    (bs.length+1+capOffset kind : ℤ) ≤
      (pop a : ℤ)+(bs.map (fun b => (pop b : ℤ))).sum+capCost cap := by
  have hr := full_rows_lower a bs hrows
  have hc := cap_bound kind _ cap hcap
  omega

theorem charges_zero_from (a : Mask) (bs : List Mask) (h : LegalFrom a bs)
    (hz : chargesFrom a bs=0) : ZeroFrom a bs := by
  induction bs generalizing a with
  | nil => trivial
  | cons b bs ih =>
    have hs := stepCharge_nonneg a b h.1
    have ht := chargesFrom_nonneg b bs h.2
    have hstep : stepCharge a b=0 := by simp only [chargesFrom] at hz; omega
    have htail : chargesFrom b bs=0 := by simp only [chargesFrom] at hz; omega
    refine ⟨⟨h.1,?_⟩,ih b h.2 htail⟩
    unfold stepCharge at hstep
    omega

theorem capped_strip_equality (a : Mask) (bs : List Mask) (kind : CapKind) (cap : CapMask)
    (hrows : LegalFrom a bs) (hcap : CapLegal kind (lastFrom a bs) cap)
    (heq : (pop a : ℤ)+(bs.map (fun b => (pop b : ℤ))).sum+capCost cap =
      bs.length+1+capOffset kind) :
    pop a+phi a=1 ∧ ZeroFrom a bs ∧ capCost cap=capOffset kind+phi (lastFrom a bs) := by
  have hb := firstCharge_nonneg a
  have hs := chargesFrom_nonneg a bs hrows
  have hc := cap_bound kind _ cap hcap
  have ht := telescoping a bs
  have hfirst : firstCharge a=0 := by omega
  have hsum : chargesFrom a bs=0 := by omega
  refine ⟨?_,charges_zero_from a bs hrows hsum,?_⟩
  · unfold firstCharge at hfirst; omega
  · omega

#print axioms capped_strip_lower
#print axioms capped_strip_equality
end Erdos168G1.Strip
end

-- ===== G1.NormalizedCap =====
section
namespace Erdos168G1.Strip

def repairCap (a : Mask) (c : CapMask) : CapMask :=
  if a=0 then ⟨c.val/2*2,by have := c.isLt; omega⟩ else c

def capColumn (c : CapMask) (i : Fin 3) : ℕ :=
  if i.val=0 then capFirst c else if i.val=1 then capSecond c else 0

theorem repair_cap_cost (kind : CapKind) (a : Mask) (c : CapMask)
    (ha : Small a) (hc : CapLegal kind a c) (he : capCost c=capOffset kind+phi a) :
    capCost (repairCap a c)=capOffset kind := by
  have ht : ∀ kind a c, Small a → CapLegal kind a c → capCost c=capOffset kind+phi a →
      capCost (repairCap a c)=capOffset kind := by decide +kernel
  exact ht kind a c ha hc he

theorem repair_cap_column (kind : CapKind) (a : Mask) (c : CapMask)
    (ha : Small a) (hc : CapLegal kind a c) (he : capCost c=capOffset kind+phi a) (i : Fin 3) :
    (capColumn (repairCap a c) i : ℤ)+(if i.val=0 then (phi a : ℤ) else 0)=capColumn c i := by
  have ht : ∀ kind a c, Small a → CapLegal kind a c → capCost c=capOffset kind+phi a →
      ∀ i : Fin 3, (capColumn (repairCap a c) i : ℤ)+(if i.val=0 then (phi a : ℤ) else 0)=capColumn c i := by
    decide +kernel
  exact ht kind a c ha hc he i

theorem small_last (a : Mask) (bs : List Mask) (ha : Small a) (h : ZeroFrom a bs) :
    Small (lastFrom a bs) := by
  induction bs generalizing a with
  | nil => exact ha
  | cons b bs ih => exact ih b (zero_step_small a b ha h.1) h.2

/-- Normalization and terminal repair preserve the THREE ORIGINAL populations,
not just total cost. The outside boundary bit remains pointwise unchanged. -/
theorem normalization_with_cap_columns (a : Mask) (bs : List Mask) (kind : CapKind) (c : CapMask)
    (hf : pop a+phi a=1) (hz : ZeroFrom a bs)
    (hc : CapLegal kind (lastFrom a bs) c)
    (he : capCost c=capOffset kind+phi (lastFrom a bs)) (i : Fin 3) :
    columnSum ((a::bs).map normalizeMask) i + capColumn (repairCap (lastFrom a bs) c) i =
    columnSum (a::bs) i + capColumn c i := by
  have hw := normalized_column_sum a bs hf hz i
  have ht := repair_cap_column kind (lastFrom a bs) c
    (small_last a bs (initial_zero_small a hf) hz) hc he i
  omega

theorem normalized_cap_B (a : Mask) (c : CapMask) (ha : Small a)
    (hc : CapLegal .B a c) (he : capCost c=phi a) :
    asLetter a=Words.Letter.L ∨ asLetter a=Words.Letter.M := by
  have ht : ∀ a c, Small a → CapLegal .B a c → capCost c=phi a →
      asLetter a=Words.Letter.L ∨ asLetter a=Words.Letter.M := by decide +kernel
  exact ht a c ha hc he

theorem normalized_cap_C (a : Mask) (c : CapMask) (ha : Small a)
    (hc : CapLegal .C a c) (he : capCost c=phi a) : asLetter a=Words.Letter.M := by
  have ht : ∀ a c, Small a → CapLegal .C a c → capCost c=phi a →
      asLetter a=Words.Letter.M := by decide +kernel
  exact ht a c ha hc he

theorem normalized_cap_double (a : Mask) (c : CapMask) (ha : Small a) (hc : CapLegal .H a c)
    (he : capCost c=1+phi a) : asLetter a=Words.Letter.M ∧ c=4 := by
  have ht : ∀ a c, Small a → CapLegal .H a c →
      capCost c=1+phi a → asLetter a=Words.Letter.M ∧ c=4 := by decide +kernel
  exact ht a c ha hc he

#print axioms normalization_with_cap_columns
#print axioms normalized_cap_double
end Erdos168G1.Strip
end

-- ===== G1.BlockGrammar =====
section
namespace Erdos168G1.Words
open Letter

inductive Blocks : List Letter → Prop
  | nil : Blocks []
  | m {w} : Blocks w → Blocks (M::w)
  | rlm {w} : Blocks w → Blocks (R::L::M::w)

theorem strip_M {w : List Letter} (hv : Valid (M::w))
    (he : edges M L (M::w) = 0) (hl : last L (M::w)=0) (hr : last R (M::w)=0) :
    Valid w ∧ edges M L w=0 ∧ first L w=0 ∧ last L w=0 ∧ last R w=0 := by
  cases w with
  | nil => simp [Valid,edges,first,last]
  | cons a ws =>
    have htail := hv.2
    cases a <;> simp_all [edges,first,last] <;> omega

theorem blocks_of_no_ML (w : List Letter) (hv : Valid w)
    (he : edges M L w=0) (hf : first L w=0)
    (hl : last L w=0) (hr : last R w=0) : Blocks w := by
  cases w with
  | nil => exact .nil
  | cons a ws =>
    cases a with
    | L => simp [first] at hf
    | M =>
      obtain ⟨hv',he',hf',hl',hr'⟩ := strip_M hv he hl hr
      exact .m (blocks_of_no_ML ws hv' he' hf' hl' hr')
    | R =>
      cases ws with
      | nil => simp [last] at hr
      | cons b bs =>
        cases b with
        | M => simp [Valid,Step] at hv
        | R => simp [Valid,Step] at hv
        | L =>
          cases bs with
          | nil => simp [last] at hl
          | cons c cs =>
            cases c with
            | L => simp [Valid,Step] at hv
            | R => simp [Valid,Step] at hv
            | M =>
              have hv0 : Valid (M::cs) := hv.2.2
              have he0 : edges M L (M::cs)=0 := by simpa [edges] using he
              have hl0 : last L (M::cs)=0 := hl
              have hr0 : last R (M::cs)=0 := hr
              obtain ⟨hv',he',hf',hl',hr'⟩ := strip_M hv0 he0 hl0 hr0
              exact .rlm (blocks_of_no_ML cs hv' he' hf' hl' hr')
termination_by w.length

def blockPower : ℕ → List Letter
  | 0 => []
  | n+1 => R::L::M::blockPower n

theorem blocks_counts {w : List Letter} (h : Blocks w) :
    count L w = count R w ∧ count L w ≤ count M w := by
  induction h with
  | nil => simp [count]
  | m h ih => simp only [count] at *; simp_all; omega
  | rlm h ih => simp only [count] at *; simp_all; omega

theorem blocks_no_extra {w : List Letter} (h : Blocks w)
    (heq : count M w = count L w) : w = blockPower (count L w) := by
  induction h with
  | nil => rfl
  | @m ws h ih =>
    have := (blocks_counts h).2
    simp [count] at heq
    omega
  | @rlm ws h ih =>
    have heq' : count M ws = count L ws := by simp [count] at heq; omega
    have ht := ih heq'
    have hc : count L (R::L::M::ws) = count L ws+1 := by simp [count]; omega
    rw [hc,blockPower]
    exact congrArg (fun w => R::L::M::w) ht

theorem blocks_one_extra {w : List Letter} (h : Blocks w)
    (heq : count M w = count L w + 1) :
    ∃ i j, i+j=count L w ∧ w=blockPower i ++ M::blockPower j := by
  induction h with
  | nil => simp [count] at heq
  | @m ws h ih =>
    have ht : count M ws=count L ws := by simp [count] at heq; omega
    have hp := blocks_no_extra h ht
    refine ⟨0,count L ws,?_,?_⟩
    · simp [count]
    · change M::ws = M::blockPower (count L ws)
      exact congrArg (List.cons M) hp
  | @rlm ws h ih =>
    have ht : count M ws=count L ws+1 := by simp [count] at heq; omega
    obtain ⟨i,j,hij,hw⟩ := ih ht
    refine ⟨i+1,j,?_,?_⟩
    · simp [count]; omega
    · simp [blockPower,hw]

/-- Arbitrary-length one-switch equality language used by 122 and vertical C1. -/
theorem balanced_one_switch (w : List Letter) (hv : Valid w)
    (hrl : count R w=count L w) (hml : count M w=count L w+1)
    (hl : last L w=0) (hr : last R w=0) :
    ∃ i j, i+j=count L w ∧ w=blockPower i ++ M::blockPower j := by
  obtain ⟨he,hf⟩ := balanced_no_ml w hv (by omega)
  exact blocks_one_extra (blocks_of_no_ML w hv he hf hl hr) hml

#print axioms blocks_of_no_ML
#print axioms balanced_one_switch
end Erdos168G1.Words
end

-- ===== G1.PartialBlockGrammar =====
section
namespace Erdos168G1.Words
open Letter

inductive PartialBlocks : List Letter → Prop
  | nil : PartialBlocks []
  | r : PartialBlocks [R]
  | rl : PartialBlocks [R,L]
  | m {w} : PartialBlocks w → PartialBlocks (M::w)
  | rlm {w} : PartialBlocks w → PartialBlocks (R::L::M::w)

theorem strip_M_partial {w : List Letter} (hv : Valid (M::w))
    (he : edges M L (M::w)=0) : Valid w ∧ edges M L w=0 ∧ first L w=0 := by
  cases w with
  | nil => simp [Valid,edges,first]
  | cons a ws =>
    have htail := hv.2
    cases a <;> simp_all [edges,first] <;> omega

theorem partial_blocks_of_no_ML (w : List Letter) (hv : Valid w)
    (he : edges M L w=0) (hf : first L w=0) : PartialBlocks w := by
  cases w with
  | nil => exact .nil
  | cons a ws =>
    cases a with
    | L => simp [first] at hf
    | M =>
      obtain ⟨hv',he',hf'⟩ := strip_M_partial hv he
      exact .m (partial_blocks_of_no_ML ws hv' he' hf')
    | R =>
      cases ws with
      | nil => exact .r
      | cons b bs =>
        cases b with
        | M => simp [Valid,Step] at hv
        | R => simp [Valid,Step] at hv
        | L =>
          cases bs with
          | nil => exact .rl
          | cons c cs =>
            cases c with
            | L => simp [Valid,Step] at hv
            | R => simp [Valid,Step] at hv
            | M =>
              have hv0 : Valid (M::cs) := hv.2.2
              have he0 : edges M L (M::cs)=0 := by simpa [edges] using he
              obtain ⟨hv',he',hf'⟩ := strip_M_partial hv0 he0
              exact .rlm (partial_blocks_of_no_ML cs hv' he' hf')
termination_by w.length

theorem partial_blocks_decompose {w : List Letter} (h : PartialBlocks w) :
    ∃ u v, Blocks u ∧ (v=[] ∨ v=[R] ∨ v=[R,L]) ∧ w=u++v := by
  induction h with
  | nil => exact ⟨[],[],.nil,Or.inl rfl,rfl⟩
  | r => exact ⟨[],[R],.nil,Or.inr (Or.inl rfl),rfl⟩
  | rl => exact ⟨[],[R,L],.nil,Or.inr (Or.inr rfl),rfl⟩
  | @m w h ih =>
    obtain ⟨u,v,hu,hv,hw⟩ := ih
    exact ⟨M::u,v,.m hu,hv,by simp [hw]⟩
  | @rlm w h ih =>
    obtain ⟨u,v,hu,hv,hw⟩ := ih
    exact ⟨R::L::M::u,v,.rlm hu,hv,by simp [hw]⟩

theorem count_append (a : Letter) (u v : List Letter) :
    count a (u++v)=count a u+count a v := by
  induction u with
  | nil => simp [count]
  | cons b bs ih => simp only [List.cons_append,count,ih]; omega

#print axioms partial_blocks_of_no_ML
end Erdos168G1.Words
end

-- ===== G1.PeriodicWords =====
section
/-! Paper §5, identity (id3), and §6, Lemma `lem:212words`: a valid word without the
factors `ML`, `MM` and without an initial `L` runs through the cycle `R → L → M → R`. -/

namespace Erdos168G1.Words
open Letter

theorem count_nonempty_last (w : List Letter) (h : w ≠ []) :
    last L w + last M w + last R w = 1 := by
  induction w with
  | nil => exact absurd rfl h
  | cons a ws ih =>
    cases ws with
    | nil => cases a <;> decide
    | cons b bs => exact ih (by simp)

/-- Paper (id3): the sum of (id1) and (id2). -/
theorem forced_identity (w : List Letter) (h : Valid w) (hne : w ≠ []) :
    count M w + 1 = count R w + edges M L w + edges M M w + first L w +
      first M w + last M w := by
  have h1 := lr_identity w h
  have h2 := lm_identity w h
  have h3 := count_nonempty_last w hne
  omega

/-- A word starting with `R` (or empty) without `ML`, `MM` is `(RLM)^q` followed by a
tail of length at most two. -/
theorem periodic_from_R (w : List Letter) (hv : Valid w)
    (hML : edges M L w = 0) (hMM : edges M M w = 0) (hstart : first L w = 0 ∧ first M w = 0) :
    ∃ q tail, w = blockPower q ++ tail ∧ tail.length ≤ 2 := by
  match w, hv, hML, hMM, hstart with
  | [], _, _, _, _ => exact ⟨0, [], rfl, by simp⟩
  | L :: _, _, _, _, hs => simp [first] at hs
  | M :: _, _, _, _, hs => simp [first] at hs
  | [R], _, _, _, _ => exact ⟨0, [R], rfl, by simp⟩
  | R :: L :: [], _, _, _, _ => exact ⟨0, [R, L], rfl, by simp⟩
  | R :: M :: _, hv, _, _, _ => simp [Valid, Step] at hv
  | R :: R :: _, hv, _, _, _ => simp [Valid, Step] at hv
  | R :: L :: L :: _, hv, _, _, _ => simp [Valid, Step] at hv
  | R :: L :: R :: _, hv, _, _, _ => simp [Valid, Step] at hv
  | R :: L :: M :: [], _, _, _, _ => exact ⟨1, [], rfl, by simp⟩
  | R :: L :: M :: L :: _, _, hML, _, _ => simp [edges] at hML
  | R :: L :: M :: M :: _, _, _, hMM, _ => simp [edges] at hMM
  | R :: L :: M :: R :: ws, hv, hML, hMM, _ =>
    have hv' : Valid (R :: ws) := hv.2.2.2
    have hML' : edges M L (R :: ws) = 0 := by simpa [edges] using hML
    have hMM' : edges M M (R :: ws) = 0 := by simpa [edges] using hMM
    obtain ⟨q, tail, hw, ht⟩ := periodic_from_R (R :: ws) hv' hML' hMM' (by simp [first])
    exact ⟨q + 1, tail, by simp [blockPower, hw], ht⟩
termination_by w.length

/-- Paper Lemma `lem:212words`. -/
theorem periodic_words (w : List Letter) (hv : Valid w)
    (hML : edges M L w = 0) (hMM : edges M M w = 0) (hL : first L w = 0) :
    (∃ q tail, w = blockPower q ++ tail ∧ tail.length ≤ 2) ∨
      (∃ q tail, w = M :: (blockPower q ++ tail) ∧ tail.length ≤ 2) := by
  match w, hv, hML, hMM, hL with
  | [], hv, hML, hMM, _ => exact Or.inl (periodic_from_R [] hv hML hMM (by simp [first]))
  | L :: _, _, _, _, hL => simp [first] at hL
  | R :: ws, hv, hML, hMM, _ =>
    exact Or.inl (periodic_from_R (R :: ws) hv hML hMM (by simp [first]))
  | [M], _, _, _, _ => exact Or.inr ⟨0, [], rfl, by simp⟩
  | M :: L :: _, _, hML, _, _ => simp [edges] at hML
  | M :: M :: _, _, _, hMM, _ => simp [edges] at hMM
  | M :: R :: ws, hv, hML, hMM, _ =>
    have hv' : Valid (R :: ws) := hv.2
    have hML' : edges M L (R :: ws) = 0 := by simpa [edges] using hML
    have hMM' : edges M M (R :: ws) = 0 := by simpa [edges] using hMM
    obtain ⟨q, tail, hw, ht⟩ := periodic_from_R (R :: ws) hv' hML' hMM' (by simp [first])
    exact Or.inr ⟨q, tail, by simp [hw], ht⟩

#print axioms forced_identity
#print axioms periodic_words
end Erdos168G1.Words
end

-- ===== G1.WordPositions =====
section
namespace Erdos168G1.Words
open Letter

def positions (a : Letter) (w : List Letter) : Finset ℕ :=
  (Finset.range w.length).filter (fun i => w[i]?=some a)

theorem positions_card (a : Letter) (w : List Letter) :
    (positions a w).card=count a w := by
  induction w with
  | nil => simp [positions,count]
  | cons b ws ih =>
    simp only [positions,Finset.card_filter,List.length_cons] at *
    rw [Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq]
    simpa only [count,eq_comm,Nat.add_comm] using
      congrArg (fun x : ℕ => x+(if b=a then 1 else 0)) ih

theorem valid_at {w : List Letter} (hv : Valid w) (i : ℕ) (hi : i+1<w.length) :
    ∃ a b, w[i]?=some a ∧ w[i+1]?=some b ∧ Step a b := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a ws ih =>
    cases ws with
    | nil => simp at hi
    | cons b bs =>
      cases i with
      | zero => exact ⟨a,b,rfl,rfl,hv.1⟩
      | succ i =>
        have ht := ih hv.2 i (by simpa using hi)
        simpa only [List.getElem?_cons_succ,Nat.succ_eq_add_one] using ht

theorem last_get {w : List Letter} (h : 0<w.length) (a : Letter) :
    last a w=if w[w.length-1]?=some a then 1 else 0 := by
  induction w with
  | nil => simp at h
  | cons b ws ih =>
    cases ws with
    | nil => simp [last,eq_comm]
    | cons c cs =>
      have hh := ih (by simp)
      simpa only [List.length_cons,Nat.add_sub_cancel,List.getElem?_cons_succ,last] using hh

theorem first_get (w : List Letter) (a : Letter) :
    first a w=if w[0]?=some a then 1 else 0 := by
  cases w <;> simp [first,eq_comm]

def internalPositions (a : Letter) (w : List Letter) : Finset ℕ :=
  (positions a w).filter (fun i => 0<i ∧ i+1<w.length)

theorem internal_positions_card (a : Letter) (w : List Letter) (hw : 2≤w.length) :
    (internalPositions a w).card+first a w+last a w=count a w := by
  have hc := positions_card a w
  have h0 := Finset.card_filter_add_card_filter_not (s:=positions a w) (fun i => i=0)
  have h1 := Finset.card_filter_add_card_filter_not
    (s:=(positions a w).filter (fun i => ¬i=0)) (fun i => i=w.length-1)
  have hz : ((positions a w).filter (fun i => i=0)).card=first a w := by
    rw [first_get]
    by_cases he : w[0]?=some a
    · have hs : (positions a w).filter (fun i => i=0)={0} := by
        ext i
        simp only [positions,Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · intro h; subst i; exact ⟨⟨by omega,he⟩,rfl⟩
      rw [hs,if_pos he]; rfl
    · have hs : (positions a w).filter (fun i => i=0)=∅ := by
        ext i
        simp only [positions,Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false]
        rintro ⟨⟨_,hm⟩,rfl⟩
        exact he hm
      rw [hs,if_neg he]; rfl
  have hl : (((positions a w).filter (fun i => ¬i=0)).filter
      (fun i => i=w.length-1)).card=last a w := by
    rw [last_get (by omega)]
    by_cases he : w[w.length-1]?=some a
    · have hs : ((positions a w).filter (fun i => ¬i=0)).filter
          (fun i => i=w.length-1)={w.length-1} := by
        ext i
        simp only [positions,Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · intro h; subst i; exact ⟨⟨⟨by omega,he⟩,by omega⟩,rfl⟩
      rw [hs,if_pos he]; rfl
    · have hs : ((positions a w).filter (fun i => ¬i=0)).filter
          (fun i => i=w.length-1)=∅ := by
        ext i
        simp only [positions,Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false]
        rintro ⟨⟨⟨_,hm⟩,_⟩,rfl⟩
        exact he hm
      rw [hs,if_neg he]; rfl
  have hi : ((positions a w).filter (fun i => ¬i=0)).filter
      (fun i => ¬i=w.length-1)=internalPositions a w := by
    ext i
    simp only [internalPositions,positions,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨hb,he⟩,h0⟩,h1⟩; exact ⟨⟨hb,he⟩,by omega,by omega⟩
    · rintro ⟨⟨hb,he⟩,h0,h1⟩; exact ⟨⟨⟨hb,he⟩,by omega⟩,by omega⟩
  rw [hz] at h0
  rw [hl,hi] at h1
  omega

#print axioms internal_positions_card
end Erdos168G1.Words
end

-- ===== G1.HorizontalGrammar =====
section
namespace Erdos168G1.Words
open Letter

theorem last_append_nonempty (a : Letter) (u v : List Letter) (hv : v≠[]) :
    last a (u++v)=last a v := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
    cases he : bs++v with
    | nil => have hh := List.append_eq_nil_iff.mp he; exact False.elim (hv hh.2)
    | cons c cs => simpa only [List.cons_append,he,last] using ih

end Erdos168G1.Words
end

-- ===== G1.VerticalLanguage =====
section
namespace Erdos168G1.Words
open Letter

theorem vertical_B_word (w : List Letter) (hv : Valid w) (hr : last R w=0)
    (hlr : count L w=count R w) (hml : count M w=count L w) :
    (∃ v, w=blockPower v) ∨
    (∃ i j, w=(blockPower i ++ M::blockPower j)++[R,L]) := by
  obtain ⟨he,hf⟩ := balanced_no_ml w hv (by omega)
  obtain ⟨u,v,hu,hv',hw⟩ := partial_blocks_decompose (partial_blocks_of_no_ML w hv he hf)
  rcases hv' with rfl | rfl | rfl
  · simp only [List.append_nil] at hw
    subst w
    exact Or.inl ⟨count L u,blocks_no_extra hu hml⟩
  · have hc := (blocks_counts hu).1
    simp [hw,count_append,count] at hlr
    omega
  · have hm : count M u=count L u+1 := by
      rw [hw] at hml
      simp [count_append,count] at hml
      omega
    obtain ⟨i,j,_,heq⟩ := blocks_one_extra hu hm
    exact Or.inr ⟨i,j,by rw [hw,heq]⟩

theorem vertical_C_word (w : List Letter) (hv : Valid w)
    (hl : last L w=0) (hr : last R w=0) (hlr : count L w=count R w)
    (hm : count M w=count L w ∨ count M w=count L w+1) :
    (∃ v, w=blockPower v) ∨ (∃ i j, w=blockPower i ++ M::blockPower j) := by
  obtain ⟨he,hf⟩ := balanced_no_ml w hv (by omega)
  have hb := blocks_of_no_ML w hv he hf hl hr
  rcases hm with hm | hm
  · exact Or.inl ⟨count L w,blocks_no_extra hb hm⟩
  · obtain ⟨i,j,_,hw⟩ := blocks_one_extra hb hm
    exact Or.inr ⟨i,j,hw⟩

def VerticalForms (w : List Letter) : Prop :=
  (∃ v, w=blockPower v) ∨
  (∃ i j, w=blockPower i ++ M::blockPower j) ∨
  (∃ i j, w=(blockPower i ++ M::blockPower j)++[R,L])

theorem blockPower_length (v : ℕ) : (blockPower v).length=3*v := by
  induction v with
  | zero => rfl
  | succ v ih => simp [blockPower,ih]; omega

theorem vertical_forms_trace (w : List Letter) (h : VerticalForms w) (hlen : 4≤w.length) :
    (w.take 3=[R,L,M] ∨ w.take 3=[M,R,L]) ∧ w[3]?≠some L := by
  rcases h with ⟨v,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩
  · cases v with
    | zero => simp [blockPower] at hlen
    | succ v =>
      cases v with
      | zero => simp [blockPower] at hlen
      | succ v => simp [blockPower]
  · cases i with
    | zero =>
      cases j with
      | zero => simp [blockPower] at hlen
      | succ j => simp [blockPower]
    | succ i =>
      cases i with
      | zero => simp [blockPower]
      | succ i => simp [blockPower]
  · cases i with
    | zero =>
      cases j with
      | zero => simp [blockPower] at hlen
      | succ j => simp [blockPower]
    | succ i =>
      cases i with
      | zero => simp [blockPower]
      | succ i => simp [blockPower]

#print axioms vertical_forms_trace
end Erdos168G1.Words
end

-- ===== G1.OneSwitchTail =====
section
namespace Erdos168G1.Words
open Letter

theorem blockPower_snoc (q : ℕ) : blockPower (q+1)=blockPower q++[R,L,M] := by
  induction q with
  | zero => rfl
  | succ q ih => simpa only [blockPower,List.cons_append] using congrArg (fun w => R::L::M::w) ih

theorem one_switch_suffix (i j : ℕ) (hj : 0<j) :
    ∃ u, blockPower i++M::blockPower j=u++[R,L,M] := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  refine ⟨blockPower i++M::blockPower r,?_⟩
  rw [show r.succ=r+1 from rfl,blockPower_snoc]
  simp only [List.append_assoc,List.cons_append]

theorem suffix_RLM_positions (u : List Letter) :
    (u++[R,L,M])[(u++[R,L,M]).length-3]?=some R ∧
    (u++[R,L,M])[(u++[R,L,M]).length-2]?=some L ∧
    last M (u++[R,L,M])=1 := by
  have h0 : (u++[R,L,M]).length-3=u.length := by simp
  have h1 : (u++[R,L,M]).length-2=u.length+1 := by simp
  rw [h0,h1,List.getElem?_append_right (by omega : u.length≤u.length),
    List.getElem?_append_right (by omega : u.length≤u.length+1),
    last_append_nonempty M u [R,L,M] (by simp)]
  simp [last]

theorem one_switch_first (i j : ℕ) (hi : 0<i) :
    first M (blockPower i++M::blockPower j)=0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  simp [blockPower,first]

#print axioms suffix_RLM_positions
end Erdos168G1.Words
end
