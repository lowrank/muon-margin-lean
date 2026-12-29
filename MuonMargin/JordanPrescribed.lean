module

public import MuonMargin.Prescribed
public import MuonMargin.JordanRecovery

/-! # The prescribed schedule for Jordan's coefficients -/

public section
open Filter Set MeasureTheory Polynomial
open scoped Topology
namespace MuonMargin

theorem jordan_prescribed_recovery {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ Icc (90400254/10^8:ℝ) (90400257/10^8), PrescribedRecovery quintic ε μ := by
  let Q : ℝ[X] := C (6889/2000)-C (191/40)*X+C (4063/2000)*X^2
  have eq : (fun s : ℝ ↦ s*Q.eval (s^2))=quintic := by
    funext s; simp [Q,quintic,slope]; ring
  have hq : 0 < Q.eval 0 := by norm_num [Q]
  have positive (s : ℝ) (hs : 0 < s) : 0 < quintic s := by
    have q : 0 < 6889/2000-(191/40)*s^2+(4063/2000)*s^4 := by
      nlinarith only [sq_nonneg (4063*s^2-4775)]
    unfold quintic slope
    nlinarith only [mul_pos hs q]
  obtain ⟨μ,hm,avg⟩ := jordan_ae_average
  have hμ : 0 < μ := by linarith only [hm.1]
  refine ⟨μ,hm,?_⟩
  rw [← eq]
  refine prescribed_recovery Q jordanCounts hε hμ (M:=5/4) (by norm_num) hq ?_
    jordanCounts_nonempty jordanCounts_large ?_
  · rw [eq]; exact fun s hs ↦ ⟨positive s hs.1,(quintic_range hs.1.le hs.2).2⟩
  · simpa only [eq] using avg

end MuonMargin
