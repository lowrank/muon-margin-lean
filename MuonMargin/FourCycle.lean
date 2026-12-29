module

public import MuonMargin.PolynomialTraining
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The four phases of a scalar response and the corresponding matrix average -/

@[expose] public section
open Filter
open scoped BigOperators Topology
namespace MuonMargin

/-- Average of four successive responses, starting with the initial value. -/
noncomputable def fourMean (p : ℝ → ℝ) (s : ℝ) : ℝ :=
  (s + p s + p^[2] s + p^[3] s)/4

/-- The four interval hypotheses for a trapping return map. -/
theorem contracting_four_return {p : ℝ → ℝ} {I J K L : Set ℝ} (hc : IsClosed I)
    (hi : I.Nonempty) (hi₀ : Set.MapsTo p I J) (hi₁ : Set.MapsTo p J K)
    (hi₂ : Set.MapsTo p K L) (hi₃ : Set.MapsTo p L I)
    {a b c d : NNReal} (l₀ : LipschitzOnWith a p I) (l₁ : LipschitzOnWith b p J)
    (l₂ : LipschitzOnWith c p K) (l₃ : LipschitzOnWith d p L) (hq : d*(c*(b*a)) < 1) :
    ∃ ξ ∈ I, p^[4] ξ = ξ ∧ ∀ s ∈ I, Tendsto (fun t : ℕ ↦ p^[4*t] s) atTop (𝓝 ξ) := by
  have mm₁ := hi₁.comp hi₀
  have mm₂ := hi₂.comp mm₁
  have hm : Set.MapsTo p^[4] I I := hi₃.comp mm₂
  have lip : LipschitzOnWith (d*(c*(b*a))) p^[4] I :=
    l₃.comp (l₂.comp (l₁.comp l₀ hi₀) mm₁) mm₂
  have ctr : ContractingWith (d*(c*(b*a))) (hm.restrict (p^[4]) I I) :=
    ⟨hq, fun x y ↦ lip x.property y.property⟩
  obtain ⟨x, hx⟩ := hi
  obtain ⟨ξ,hξ,hfix,_,_⟩ := ContractingWith.exists_fixedPoint' hc.isComplete hm ctr hx
    (edist_ne_top _ _)
  refine ⟨ξ,hξ,hfix,fun s hs ↦ ?_⟩
  obtain ⟨y,hy,hyfix,hlim,_⟩ := ContractingWith.exists_fixedPoint' hc.isComplete hm ctr hs
    (edist_ne_top _ _)
  have hsameness := lip.dist_le_mul y hy ξ hξ
  rw [hyfix.eq,hfix.eq] at hsameness
  have hq' : ((d*(c*(b*a)) : NNReal):ℝ) < 1 := by exact_mod_cast hq
  have hyξ : y = ξ := by
    apply dist_eq_zero.mp
    have : dist y ξ = 0 := by
      by_contra! hn
      nlinarith only [hsameness, mul_pos (sub_pos.mpr hq') (lt_of_le_of_ne dist_nonneg (Ne.symm hn))]
    exact this
  simpa only [Function.iterate_mul, hyξ] using hlim

/-- Once the return map converges, each phase has its own limit and their mean is common. -/
theorem four_phase_mean {p : ℝ → ℝ} (hp : Continuous p) {s ξ : ℝ}
    (hξ : p^[4] ξ = ξ) (h : Tendsto (fun t : ℕ ↦ p^[4*t] s) atTop (𝓝 ξ)) (i : ℕ) :
    Tendsto (fun t : ℕ ↦ fourMean p (p^[4*t+i] s)) atTop (𝓝 (fourMean p ξ)) := by
  have periodic (u : ℝ) (hu : p^[4] u = u) : fourMean p (p u) = fourMean p u := by
    change (p u + p (p u) + p (p (p u)) + p (p (p (p u))))/4 =
      (u + p u + p (p u) + p (p (p u)))/4
    change p (p (p (p u))) = u at hu
    rw [hu]; ring
  have orbit (j : ℕ) : fourMean p (p^[j] ξ) = fourMean p ξ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', periodic _ ?_, ih]
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hξ]
  have continuousMean : Continuous (fourMean p) := by
    unfold fourMean
    exact (((continuous_id.add hp).add (hp.iterate 2)).add (hp.iterate 3)).div_const 4
  have ht := continuousMean.continuousAt.tendsto.comp ((hp.iterate i).continuousAt.tendsto.comp h)
  rw [← orbit i]
  exact ht.congr (fun t ↦ by simp only [Function.comp_apply, Nat.add_comm (4*t) i, Function.iterate_add_apply])

/-- The polar factor of the compact singular decomposition, zero on the kernel. -/
noncomputable def compactPolar {m r : ℕ} (z : FMatrix m r) : FMatrix m r :=
  spectralMap (fun _ ↦ 1) z

/-- At a fixed gradient the four-count average converges to the scaled polar factor whenever
the scalar averages converge at its positive normalized singular inputs. -/
theorem four_average_polar {m r : ℕ} (z : FMatrix m r) (p : ℝ → ℝ) {a μ : ℝ}
    (h : ∀ j : Fin r, ‖rightPart z j‖ ≠ 0 →
      Tendsto (fun k : ℕ ↦ fourMean p (p^[4*k] (a*‖rightPart z j‖))) atTop (𝓝 μ)) :
    Tendsto (fun k : ℕ ↦ (4:ℝ)⁻¹ • ∑ i ∈ Finset.range 4,
      spectralMap (fun s ↦ p^[4*k+i] (a*s)) z) atTop (𝓝 (μ • compactPolar z)) := by
  let f (k : ℕ) (s : ℝ) := fourMean p (p^[4*k] (a*s))
  have he (k : ℕ) : (4:ℝ)⁻¹ • ∑ i ∈ Finset.range 4,
      spectralMap (fun s ↦ p^[4*k+i] (a*s)) z = spectralMap (f k) z := by
    unfold spectralMap
    rw [Finset.sum_comm, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [← Finset.sum_smul, smul_smul]
    congr 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.add_zero, f, fourMean, Function.iterate_succ_apply', Function.iterate_zero_apply]
    ring
  simp_rw [he]
  unfold compactPolar spectralMap
  rw [Finset.smul_sum]
  apply tendsto_finsetSum
  intro j _
  by_cases hz : ‖rightPart z j‖ = 0
  · simp [hz]
  · simp only [smul_smul]
    simpa only [f, div_eq_mul_inv, one_mul] using
      ((h j hz).div_const ‖rightPart z j‖).smul_const (rightPart z j)

end MuonMargin
