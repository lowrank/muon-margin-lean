module

public import MuonMargin.DiagonalMatrix
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Filter
open scoped Topology
namespace MuonMargin

private theorem harmonic_comparison {a : ℝ} (ha : 0 < a) {j t : ℕ} (hj : j ≤ t) :
    a*(Real.log ((t:ℝ)+2)-Real.log ((j:ℝ)+2)) ≤
      elapsed (fun i => a/((i:ℝ)+1)) t-elapsed (fun i => a/((i:ℝ)+1)) j := by
  have step (i : ℕ) : Real.log ((i:ℝ)+3)-Real.log ((i:ℝ)+2) ≤ 1/((i:ℝ)+1) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have hh := Real.log_le_sub_one_of_pos (show 0<((i:ℝ)+3)/(i+2) by positivity)
    have id : ((i:ℝ)+3)/(i+2)-1=1/(i+2) := by field_simp; ring
    exact hh.trans (id.le.trans (one_div_le_one_div_of_le (by positivity) (by linarith)))
  have hh := segment (f:=fun i : ℕ => a*Real.log ((i:ℝ)+2))
    (g:=elapsed (fun i => a/((i:ℝ)+1))) hj (fun i _ _ => by
      rw [elapsed_succ,Nat.cast_succ]
      have hs := mul_le_mul_of_nonneg_left (step i) ha.le
      rw [show (i:ℝ)+1+2=i+3 by ring]
      rw [mul_one_div] at hs
      linarith)
  linarith

/-- A single pair of fixed coefficients in a logarithmic-count / harmonic-step schedule
has bounded unit rises at every iteration. -/
theorem logarithmic_counts {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    BoundedUnitRise (fun t : ℕ => ⌈c*Real.log ((t:ℝ)+2)⌉₊) (fun t : ℕ => a/((t:ℝ)+1)) := by
  refine ⟨1+c/a,0,fun j t _ hj ht => ?_⟩
  have hn : ∀ i : ℕ, 0 ≤ Real.log ((i:ℝ)+2) := fun i => Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  have hu := Nat.ceil_lt_add_one (mul_nonneg hc (hn t))
  have hl := Nat.le_ceil (c*Real.log ((j:ℝ)+2))
  have hh := (harmonic_comparison ha hj).trans ht
  have hlog : Real.log ((t:ℝ)+2)-Real.log ((j:ℝ)+2) ≤ 1/a := (le_div_iff₀ ha).2 (by linarith)
  have h := mul_le_mul_of_nonneg_left hlog hc
  rw [mul_one_div] at h
  linarith

private theorem log_clock_diverges :
    Tendsto (fun t : ℕ => Real.log ((t:ℝ)+2)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

/-- The rounded square root of the logarithm meets the arbitrarily slow rise
condition, with a single additive constant valid for every positive slope. -/
theorem sqrt_log_counts {a : ℝ} (ha : 0 < a) (v : ℝ) (hv : 0 < v) :
    BoundedRise (fun t : ℕ => ⌈Real.sqrt (Real.log ((t:ℝ)+2))⌉₊)
      (fun t : ℕ => a/((t:ℝ)+1)) (Real.log slope) v := by
  let L (i : ℕ) := Real.log ((i:ℝ)+2)
  let x (i : ℕ) := Real.sqrt (L i)
  have ln (i : ℕ) : 0 ≤ L i := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  have xp (i : ℕ) : 0 ≤ x i := Real.sqrt_nonneg _
  have sx (i : ℕ) : (x i)^2=L i := Real.sq_sqrt (ln i)
  have ell : 0 < Real.log slope := Real.log_pos (by norm_num [slope])
  let b := Real.log slope/(v*a)
  have hb : 0 < b := div_pos ell (mul_pos hv ha)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_atTop.1 log_clock_diverges) (b^2))
  refine ⟨N,fun j t hj hjt => ?_⟩
  have hraw : b^2 ≤ (x j)^2 := by rw [sx]; exact hN j hj
  have hxj := (sq_le_sq₀ hb.le (xp j)).1 hraw
  have hmono : x j ≤ x t := Real.sqrt_le_sqrt <| Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hjt 2)
  have hdiff : b*(x t-x j) ≤ L t-L j := by
    nlinarith only [mul_le_mul_of_nonneg_right (show b ≤ x t+x j by linarith [xp t]) (sub_nonneg.2 hmono),sx t,sx j]
  have hid : v*a*b=Real.log slope := by dsimp [b]; field_simp
  have htime := harmonic_comparison ha hjt
  change a*(L t-L j) ≤ _ at htime
  have hu := Nat.ceil_lt_add_one (xp t)
  have hl := Nat.le_ceil (x j)
  change Real.log slope*((⌈x t⌉₊:ℝ)-(⌈x j⌉₊:ℝ)) ≤ _
  have hc : (⌈x t⌉₊:ℝ)-(⌈x j⌉₊:ℝ) ≤ (x t-x j)+1 := by linarith
  have hh : Real.log slope*(x t-x j) ≤ v*(elapsed (fun i : ℕ => a/((i:ℝ)+1)) t-
      elapsed (fun i : ℕ => a/((i:ℝ)+1)) j) := calc
    _ = v*a*(b*(x t-x j)) := by rw [← hid]; ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hdiff (mul_pos hv ha).le,
      mul_le_mul_of_nonneg_left htime hv.le]
  linarith only [hh,mul_le_mul_of_nonneg_left hc ell.le]

/-- The logarithmic schedule with both coefficients fixed is defeated by an actual
matrix example for every fixed positive stabilizer. -/
theorem logarithmic_obstruction {a c ε : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (he : 0 < ε) :
    ∃ α > (0:ℝ), ¬ Tendsto (fun t =>
      let w := run (matrixComponents 2 2) (fun _ : Fin 1 => diagonalMatrix 2 1) 0 α ε
        (fun j : ℕ => ⌈c*Real.log ((j:ℝ)+2)⌉₊) (fun j : ℕ => a/((j:ℝ)+1)) t
      inner ℝ (diagonalMatrix 2 1) w/(3*opNorm w)) atTop (𝓝 1) := by
  let η (t : ℕ) := a/((t:ℝ)+1)
  have hz : Tendsto η atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hi : Tendsto (elapsed η) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_atTop.1 log_clock_diverges) (b/a+Real.log 2)] with t ht
    have hh := harmonic_comparison ha (Nat.zero_le t)
    simp only [Nat.cast_zero,zero_add,elapsed,Finset.range_zero,Finset.sum_empty,sub_zero] at hh
    have haux : b/a ≤ Real.log ((t:ℝ)+2)-Real.log 2 := by linarith
    have hbound := (div_le_iff₀ ha).1 haux
    change b ≤ ∑ j ∈ Finset.range t,a/((j:ℝ)+1)
    linarith
  exact true_matrix_obstruction he (fun t => div_nonneg ha.le (by positivity)) hz hi
    (logarithmic_counts ha hc)

end MuonMargin
