import G1.Board

namespace Erdos168G1

/-- A coordinate-exact row description: no convex-hull substitution. -/
def Rows (D : Finset Point) (l : ℕ → ℕ) : Prop :=
  ∀ a b, (a,b) ∈ D ↔ a < l b

def Cornerless (D : Finset Point) (p : Point) : Prop :=
  ∀ a b, (a,b) ∈ D → (a+1,b) ∈ D → (a,b+1) ∈ D →
    p ≠ (a,b) ∧ p ≠ (a+1,b) ∧ p ≠ (a,b+1)

theorem erase_cornerless {D Y : Finset Point} {p : Point}
    (hc : IsCover D Y) (hp : Cornerless D p) : IsCover D (Y.erase p) := by
  refine ⟨(Finset.erase_subset _ _).trans hc.1, ?_⟩
  intro a b ha he hn
  obtain ⟨h0, h1, h2⟩ := hp a b ha he hn
  rcases hc.2 a b ha he hn with h | h | h
  · exact Or.inl (Finset.mem_erase.mpr ⟨Ne.symm h0, h⟩)
  · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨Ne.symm h1, h⟩))
  · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨Ne.symm h2, h⟩))

theorem drop_two_dead {D : Finset Point} {l : ℕ → ℕ}
    (hrows : Rows D l) (h : l 1 + 2 = l 0) :
    Cornerless D (l 0-1,0) := by
  intro a b ha he hn
  have hae := (hrows (a+1) b).mp he
  have han := (hrows a (b+1)).mp hn
  constructor
  · intro eq
    have h0 := congrArg Prod.fst eq
    have h1 := congrArg Prod.snd eq
    simp only at h0 h1
    subst b
    change a < l 1 at han
    omega
  constructor
  · intro eq
    have h0 := congrArg Prod.fst eq
    have h1 := congrArg Prod.snd eq
    simp only at h0 h1
    subst b
    change a < l 1 at han
    omega
  · intro eq
    have := congrArg Prod.snd eq
    simp only at this
    omega

theorem dead_colour_upper {D : Finset Point} {l : ℕ → ℕ}
    (hrows : Rows D l) (h : l 1 + 2 = l 0) :
    ∃ Y, IsCover D Y ∧
      Y.card + 1 = (colourPoints D ((l 0 - 1) % 3)).card := by
  let p : Point := (l 0-1,0)
  let c := (l 0-1)%3
  have hpD : p ∈ D := (hrows _ _).mpr (by omega)
  have hpC : p ∈ colourPoints D c := by
    apply Finset.mem_filter.mpr
    exact ⟨hpD, by simp [p,c,colour]⟩
  refine ⟨(colourPoints D c).erase p,
    erase_cornerless (colour_cover D c (Nat.mod_lt _ (by decide)))
      (drop_two_dead hrows h), ?_⟩
  exact Finset.card_erase_add_one hpC

def removed122 (n : ℕ) : Finset Point := {(n,0),(n+1,1),(n-1,2)}
def added122 (n : ℕ) : Finset Point := {(n+1,0),(n-1,1)}
def repair122 (D : Finset Point) (n : ℕ) : Finset Point :=
  (colourPoints D (n%3) \ removed122 n) ∪ added122 n

theorem repair122_cover {D : Finset Point} {l : ℕ → ℕ} {n : ℕ}
    (hn : 2 ≤ n) (hrows : Rows D l)
    (h0 : l 0 = n+3) (h1 : l 1 = n+2)
    (h2 : l 2 = n) (h3 : l 3 = n-2) :
    IsCover D (repair122 D n) := by
  have hadded : added122 n ⊆ D := by
    intro p hp
    simp only [added122, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact (hrows _ _).mpr (by omega)
    · exact (hrows _ _).mpr (by omega)
  refine ⟨Finset.union_subset
    ((Finset.sdiff_subset).trans (Finset.filter_subset _ _)) hadded, ?_⟩
  intro a b ha he hh
  have har := (hrows a b).mp ha
  have her := (hrows (a+1) b).mp he
  have hhr := (hrows a (b+1)).mp hh
  have hc := (colour_cover D (n%3) (Nat.mod_lt _ (by decide))).2 a b ha he hh
  have keep {p : Point} (hp : p ∈ colourPoints D (n%3))
      (hr : p ∉ removed122 n) : p ∈ repair122 D n :=
    Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp,hr⟩)
  have add {p : Point} (hp : p ∈ added122 n) : p ∈ repair122 D n :=
    Finset.mem_union_right _ hp
  rcases hc with hc | hc | hc
  · by_cases hr : (a,b) ∈ removed122 n
    · simp only [removed122, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hr
      rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · right; left; apply add; simp [added122]
      · change n+1 < l 2 at hhr; omega
      · change n-1 < l 3 at hhr; omega
    · exact Or.inl (keep hc hr)
  · by_cases hr : (a+1,b) ∈ removed122 n
    · simp only [removed122, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hr
      rcases hr with ⟨heq,rfl⟩ | ⟨heq,rfl⟩ | ⟨heq,rfl⟩
      · right; right; apply add
        have : a = n-1 := by omega
        simp [added122,this]
      · change a < l 2 at hhr; omega
      · change a < l 3 at hhr; omega
    · exact Or.inr (Or.inl (keep hc hr))
  · by_cases hr : (a,b+1) ∈ removed122 n
    · simp only [removed122, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hr
      rcases hr with ⟨heq,hb⟩ | ⟨heq,hb⟩ | ⟨heq,hb⟩
      · omega
      · have hb' : b = 0 := by omega
        left; apply add; simp [added122,heq,hb']
      · have hb' : b = 1 := by omega
        left; apply add; simp [added122,heq,hb']
    · exact Or.inr (Or.inr (keep hc hr))

theorem repair122_card {D : Finset Point} {l : ℕ → ℕ} {n : ℕ}
    (hn : 2 ≤ n) (hrows : Rows D l)
    (h0 : l 0 = n+3) (h1 : l 1 = n+2) (h2 : l 2 = n) :
    (repair122 D n).card + 1 = (colourPoints D (n%3)).card := by
  have hremove : removed122 n ⊆ colourPoints D (n%3) := by
    intro p hp
    simp only [removed122, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> apply Finset.mem_filter.mpr
    · exact ⟨(hrows _ _).mpr (by omega), by simp [colour]⟩
    · exact ⟨(hrows _ _).mpr (by omega), by simp only [colour]; omega⟩
    · exact ⟨(hrows _ _).mpr (by omega), by simp only [colour]; omega⟩
  have hdis : Disjoint (colourPoints D (n%3) \ removed122 n) (added122 n) := by
    apply Finset.disjoint_left.mpr
    intro p hp hpa
    have hpc := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    simp only [added122, Finset.mem_insert, Finset.mem_singleton] at hpa
    rcases hpa with rfl | rfl <;> simp only [colour] at hpc <;> omega
  have hr : (removed122 n).card = 3 := by
    simp [removed122, show n ≠ n-1 by omega]
  have ha : (added122 n).card = 2 := by simp [added122]
  have hc := Finset.card_le_card hremove
  unfold repair122
  rw [Finset.card_union_of_disjoint hdis, Finset.card_sdiff_of_subset hremove, hr, ha]
  omega

#print axioms dead_colour_upper
#print axioms repair122_cover
#print axioms repair122_card
end Erdos168G1
