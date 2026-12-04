import G1.Head122Geometry
import G1.HorizontalFailure

namespace Erdos168G1

theorem head122_no_bottom_colour {n q : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y) (hfail : Y.card<g n)
    (hg : G1At (n/27)) (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2)
    (hl : rowLength n 2=3*q+1) (c : ℕ) (hc : c=1 ∨ c=2) :
    ¬ (∀ p∈board (n/27), p.2=0 → colour p=c → p∈restrictedCover n Y 0 3) := by
  intro hh
  have he := original_whole_bottom_colour_budget (n/27)
    (by simpa using restricted_isCover hY 0 3) c hh
  obtain ⟨_,hr,_,hi⟩ := horizontal_failure hn hY hfail hg
  have hc3 : c<3 := by omega
  have hcan := horizontal_122_candidate hn h0 h1 h2 c hc3
  have hne : c≠(rowLength n 2+2)%3 := by omega
  rw [if_neg hne] at hcan
  obtain ⟨h3,h4,h5⟩ := head122_tail hn h0 h1 h2
  have hgc : gamma (n/27) c=0 := by
    have hh := gamma_row_cut n 3 c
    simpa [h3,h4,h5] using hh
  have hraw : candidate (n/27) c=(colourPoints (board (n/27)) c).card := by
    simp only [candidate,hgc,Nat.sub_zero]
  rw [hraw] at hcan
  have hle := g_le_candidate n c hc3
  omega

#print axioms head122_no_bottom_colour
end Erdos168G1
