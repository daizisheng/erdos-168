import G1.DiagonalMinimum
import G1.LosslessRecurrence

namespace Erdos168G1

theorem restricted_prefix_card {n : ℕ} {Y : Finset Point} (hY : Y⊆board n)
    (x y k : ℕ) :
    ((restrictedCover n Y x y).filter (fun p => p.2<k)).card=
      (Y.filter (fun p => x≤p.1 ∧ y≤p.2 ∧ p.2<y+k)).card := by
  apply Finset.card_bij (fun p _ => shift x y p)
  · intro p hp
    obtain ⟨hp,hk⟩ := Finset.mem_filter.mp hp
    have hy := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨hy,by simp only [shift]; omega⟩
  · intro p hp q hq he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    apply Prod.ext <;> simp only [shift] at hx hy <;> omega
  · intro p hp
    obtain ⟨hp,hx,hy,hk⟩ := Finset.mem_filter.mp hp
    have hs : shift x y (p.1-x,p.2-y)=p := by
      apply Prod.ext <;> simp only [shift] <;> omega
    refine ⟨(p.1-x,p.2-y),Finset.mem_filter.mpr ⟨?_,by omega⟩,hs⟩
    exact Finset.mem_filter.mpr ⟨(shift_mem_board n x y _).mp (by rw [hs]; exact hY hp),by rwa [hs]⟩

theorem first_column_four_card {Y : Finset Point}
    (h0 : (0,0)∉Y) (h3 : (0,3)∉Y)
    (h12 : ((0,1)∈Y ∧ (0,2)∉Y) ∨ ((0,1)∉Y ∧ (0,2)∈Y)) :
    ((Y.filter (fun p => p.2<4)).filter (fun p => p.1=0)).card=1 := by
  have unique (i : ℕ) (hi : i=1 ∨ i=2) (hsel : (0,i)∈Y)
      (hother : ∀ j, (j=1 ∨ j=2) → j≠i → (0,j)∉Y) :
      (Y.filter (fun p => p.2<4)).filter (fun p => p.1=0)={(0,i)} := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hp,hb⟩,ha⟩
      have hp' : (0,p.2)∈Y := by simpa only [←ha] using hp
      have hne0 : p.2≠0 := by intro hh; rw [hh] at hp'; exact h0 hp'
      have hne3 : p.2≠3 := by intro hh; rw [hh] at hp'; exact h3 hp'
      have htwo : p.2=1 ∨ p.2=2 := by omega
      have hb' : p.2=i := by
        by_contra hh
        exact hother p.2 htwo hh hp'
      exact Prod.ext ha hb'
    · rintro rfl
      exact ⟨⟨hsel,by omega⟩,rfl⟩
  rcases h12 with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · have ho : ∀ j, (j=1 ∨ j=2) → j≠1 → (0,j)∉Y := by
      intro j hj hne
      have he : j=2 := by omega
      simpa only [he] using h2
    rw [unique 1 (Or.inl rfl) h1 ho]
    rfl
  · have ho : ∀ j, (j=1 ∨ j=2) → j≠2 → (0,j)∉Y := by
      intro j hj hne
      have he : j=1 := by omega
      simpa only [he] using h1
    rw [unique 2 (Or.inr rfl) h2 ho]
    rfl

theorem diagonal_three_row_card {n : ℕ} {Y : Finset Point} (hY : IsCover (board n) Y)
    (h0 : (0,0)∉Y) (h3 : (0,3)∉Y)
    (h12 : ((0,1)∈Y ∧ (0,2)∉Y) ∨ ((0,1)∉Y ∧ (0,2)∈Y)) :
    ((restrictedCover n Y 1 1).filter (fun p => p.2<3)).card+selectedRow Y 0+1=
      (Y.filter (fun p => p.2<4)).card := by
  have ha := Finset.card_filter_add_card_filter_not (s:=Y.filter (fun p => p.2<4)) (fun p => p.1=0)
  rw [first_column_four_card h0 h3 h12] at ha
  have hb := Finset.card_filter_add_card_filter_not
    (s:=(Y.filter (fun p => p.2<4)).filter (fun p => ¬p.1=0)) (fun p => p.2=0)
  have he0 : (((Y.filter (fun p => p.2<4)).filter (fun p => ¬p.1=0)).filter
      (fun p => p.2=0))=Y.filter (fun p => p.2=0) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hy,_⟩,_⟩,hb⟩; exact ⟨hy,hb⟩
    · rintro ⟨hy,hb⟩
      have hne : p.1≠0 := by
        intro hh
        have he : p=(0,0) := Prod.ext hh hb
        exact h0 (he ▸ hy)
      exact ⟨⟨⟨hy,by omega⟩,hne⟩,hb⟩
  have he1 : (((Y.filter (fun p => p.2<4)).filter (fun p => ¬p.1=0)).filter
      (fun p => ¬p.2=0))=Y.filter (fun p => 1≤p.1 ∧ 1≤p.2 ∧ p.2<1+3) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hy,hb⟩,ha⟩,hb'⟩; exact ⟨hy,by omega,by omega,by omega⟩
    · rintro ⟨hy,ha,hb,hb'⟩; exact ⟨⟨⟨hy,by omega⟩,by omega⟩,by omega⟩
  rw [he0,he1,←restricted_prefix_card hY.1 1 1 3] at hb
  change selectedRow Y 0+_= _ at hb
  omega

#print axioms diagonal_three_row_card
end Erdos168G1
