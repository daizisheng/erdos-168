import G1.HorizontalIncrements
import G1.HorizontalShape
import G1.FirstFailure

namespace Erdos168G1

theorem gamma_le_one (n c : ℕ) : gamma n c≤1 := by
  unfold gamma
  split_ifs <;> omega

theorem horizontal_candidate_bounds {n : ℕ} (hn : 6912≤n) (c : ℕ) (hc : c<3) :
    candidate (n/27) c+rowLength n 2+1≤candidate n c ∧
    candidate n c≤candidate (n/27) c+rowLength n 2+2 := by
  have hh := first_three_drops (by omega : 256≤n)
  rcases hh with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
  · have he := horizontal_121_221_candidate hn (Or.inl h0) h1 h2 c hc
    omega
  · have he := horizontal_122_candidate hn h0 h1 h2 c hc
    split_ifs at he <;> omega
  · have he := horizontal_212_raw hn h0 h1 h2 c hc
    have hs := gamma_le_colour (n/27) c
    have hg := gamma_le_one (n/27) c
    unfold candidate at *
    omega
  · have he := horizontal_121_221_candidate hn (Or.inr h0) h1 h2 c hc
    omega

theorem horizontal_increment {n : ℕ} (hn : 6912≤n) :
    g (n/27)+rowLength n 2+1≤g n ∧ g n≤g (n/27)+rowLength n 2+2 := by
  have h0 := horizontal_candidate_bounds hn 0 (by decide)
  have h1 := horizontal_candidate_bounds hn 1 (by decide)
  have h2 := horizontal_candidate_bounds hn 2 (by decide)
  unfold g
  omega

theorem horizontal_failure {n : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y) (hfail : Y.card<g n)
    (hg : G1At (n/27)) :
    Y.card+1=g n ∧ (restrictedCover n Y 0 3).card=g (n/27) ∧
      (Y.filter (fun p => p.2<3)).card=rowLength n 2+1 ∧
      g n=g (n/27)+rowLength n 2+2 := by
  have hs := horizontal_strip_lower (by omega : 256≤n) hY
  have hi := (horizontal_increment hn).2
  have hh := first_failure_split (x:=0) (y:=3) (k:=rowLength n 2+1) hY hfail
    (by simpa using hg) (by simpa only [Nat.zero_le,true_and,not_le] using hs)
    (by simpa only [Nat.pow_zero,Nat.one_mul,show 3^3=27 from rfl,Nat.add_assoc] using hi)
  simpa only [Nat.pow_zero,Nat.one_mul,show 3^3=27 from rfl,Nat.zero_le,true_and,not_le,Nat.add_assoc] using hh

theorem head212_upper_raw_strict {n : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y) (hfail : Y.card<g n)
    (hg : G1At (n/27)) (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (c : ℕ) (hc : c<3) :
    (restrictedCover n Y 0 3).card < (colourPoints (board (n/27)) c).card := by
  obtain ⟨hcost,hr,hs,hi⟩ := horizontal_failure hn hY hfail hg
  have he := horizontal_212_raw hn h0 h1 h2 c hc
  have hle : g n≤candidate n c := by
    obtain rfl | rfl | rfl : c=0 ∨ c=1 ∨ c=2 := by omega
    all_goals unfold g; omega
  omega

theorem head212_no_bottom_colour {n : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y) (hfail : Y.card<g n)
    (hg : G1At (n/27)) (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (c : ℕ) (hc : c<3) :
    ¬ (∀ p∈board (n/27), p.2=0 → colour p=c → p∈restrictedCover n Y 0 3) := by
  intro hh
  have he := original_whole_bottom_colour_budget (n/27)
    (by simpa using restricted_isCover hY 0 3) c hh
  have hs := head212_upper_raw_strict hn hY hfail hg h0 h1 h2 c hc
  omega

#print axioms horizontal_failure
#print axioms head212_no_bottom_colour
end Erdos168G1
