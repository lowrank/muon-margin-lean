module

public import MuonMargin.RegularFeedback
public import MuonMargin.JordanLimits

/-! # End-to-end recovery for Jordan's quintic -/

public section
open Filter Set MeasureTheory
open scoped Topology
namespace MuonMargin

def jordanCounts (k : ℕ) : Finset ℕ := {k,k+1,k+2,k+3}

private theorem count_mean (k : ℕ) (s : ℝ) :
    ((jordanCounts k).card : ℝ)⁻¹ * ∑ i ∈ jordanCounts k, quintic^[i] s =
      fourMean quintic (quintic^[k] s) := by
  have one : k ∉ ({k+1,k+2,k+3} : Finset ℕ) := by simp
  have two : k+1 ∉ ({k+2,k+3} : Finset ℕ) := by simp
  have three : k+2 ∉ ({k+3} : Finset ℕ) := by simp
  simp only [jordanCounts, Finset.card_insert_of_notMem one, Finset.card_insert_of_notMem two,
    Finset.card_insert_of_notMem three, Finset.card_singleton,Finset.sum_insert one,Finset.sum_insert two,
    Finset.sum_insert three,Finset.sum_singleton, fourMean, Function.iterate_succ_apply']
  simp only [Function.iterate_zero_apply]
  push_cast
  ring

theorem jordanCounts_nonempty (k : ℕ) : (jordanCounts k).Nonempty := ⟨k,Finset.mem_insert_self ..⟩

theorem jordanCounts_large (k i : ℕ) (hi : i ∈ jordanCounts k) : k ≤ i := by
  simp only [jordanCounts,Finset.mem_insert,Finset.mem_singleton] at hi
  omega

theorem jordan_ae_average : ∃ μ ∈ Icc (90400254/10^8:ℝ) (90400257/10^8),
    ∀ᵐ s ∂(volume.restrict (Ioo (0:ℝ) 1)), Tendsto (fun k : ℕ ↦
      ((jordanCounts k).card : ℝ)⁻¹ * ∑ i ∈ jordanCounts k, quintic^[i] s) atTop (𝓝 μ) := by
  obtain ⟨ξ,_,_,_,_,_,_,_,_,hm,_,_,_,_,_,exc⟩ := jordan_three_limiting_means
  refine ⟨fourMean quintic ξ,hm,(ae_restrict_iff' measurableSet_Ioo).mpr ?_⟩
  rw [ae_iff]
  simpa only [count_mean,not_imp] using exc.measure_zero (μ:=volume)

/-- The fixed stabilizer, the exceptional inputs and their exceptional means
are all left intact. The two training rates use the certified four-cycle mean. -/
theorem jordan_feedback_recovery {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ Icc (90400254/10^8:ℝ) (90400257/10^8), ∃ g > (0:ℝ),
      SpectralOptimum A g ∧ ∃ K : ℕ → ℕ, ∃ η : ℕ → ℝ,
        Tendsto K atTop atTop ∧ (∀ t, 0 < η t) ∧ Tendsto η atTop (𝓝 0) ∧
        Tendsto (elapsed η) atTop atTop ∧ RecoveryRate A (polynomialRun quintic A w₀ ε K η) η μ g := by
  obtain ⟨μ,hm,avg⟩ := jordan_ae_average
  refine ⟨μ,hm,feedback_recovery_ae A hs w₀ quintic jordanCounts hε (by linarith only [hm.1] : 0 < μ)
    (M:=5/4) (by norm_num) (fun _ h ↦ quintic_range h.1 h.2)
    jordanCounts_nonempty jordanCounts_large avg⟩

end MuonMargin
