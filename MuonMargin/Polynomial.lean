module

public import MuonMargin.Model
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The uniform cubic error of a quintic singular-value iteration -/

@[expose] public section
open Filter
open scoped Topology
namespace MuonMargin

/-- The paper's three-parameter family, including Jordan's quintic. -/
def polynomialQuintic (a b c s : ℝ) : ℝ := a * s - b * s ^ 3 + c * s ^ 5

/-- Best uniform cubic coefficient for the amplified input. -/
noncomputable def cubicConstant (a b : ℝ) : ℝ := b / (a * (a ^ 2 - 1))

theorem jordan_iterate (k : ℕ) (s : ℝ) :
    (polynomialQuintic slope (191 / 40) (4063 / 2000))^[k] s = response k s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem cubic_identity {a b : ℝ} (ha : 1 < a) :
    cubicConstant a b * (a ^ 3 - a) = b := by
  have ha' : a ≠ 0 := by linarith
  have hs : a ^ 2 - 1 ≠ 0 := by nlinarith [sq_nonneg (a-1)]
  unfold cubicConstant
  field_simp

/-- Finite-count version of the small-input estimate. The subtracted linear term in the
coefficient records the first iterate exactly and gives the sharp uniform constant. -/
theorem quintic_cubic_estimate {a b c M s : ℝ} (ha : 1 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hM : Set.MapsTo (polynomialQuintic a b c) (Set.Icc 0 M) (Set.Icc 0 M))
    (hbc : c * M ^ 2 ≤ b) (hs : s ∈ Set.Icc 0 M) (k : ℕ) :
    let d := (polynomialQuintic a b c)^[k] s
    0 ≤ d ∧ d ≤ M ∧ d ≤ a ^ k * s ∧
      a ^ k * s - d ≤ cubicConstant a b * ((a ^ k) ^ 3 - a ^ k) * s ^ 3 := by
  have ha₀ : 0 ≤ a := by linarith
  have hC := cubic_identity (b := b) ha
  induction k with
  | zero => simpa using And.intro hs.1 (And.intro hs.2 (le_refl s))
  | succ k ih =>
    let d := (polynomialQuintic a b c)^[k] s
    obtain ⟨hd, hdM, hdx, herr⟩ := ih
    change 0 ≤ d at hd
    change d ≤ M at hdM
    change d ≤ _ at hdx
    change _ - d ≤ _ at herr
    have hm := hM (show d ∈ Set.Icc 0 M from ⟨hd, hdM⟩)
    have h₁ : c * d ^ 2 ≤ b :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hdM 2) hc).trans hbc
    have h₂ : 0 ≤ a * d - polynomialQuintic a b c d := by
      unfold polynomialQuintic
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (pow_nonneg hd 3)]
    have h₃ : a * d - polynomialQuintic a b c d ≤ b * (a ^ k * s) ^ 3 := by
      unfold polynomialQuintic
      nlinarith only [mul_nonneg hc (pow_nonneg hd 5),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hdx 3) hb]
    rw [Function.iterate_succ_apply']
    change 0 ≤ polynomialQuintic a b c d ∧ _
    refine ⟨hm.1, hm.2, ?_, ?_⟩
    · rw [pow_succ]
      nlinarith only [h₂, mul_le_mul_of_nonneg_left hdx ha₀]
    · rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left herr ha₀, h₃,
        congrArg (fun x : ℝ ↦ x * (a ^ k) ^ 3 * s ^ 3) hC]

/- The two polynomials below remove the factors s and s³ before taking s to zero. -/
private noncomputable def gain (a b c : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, s => let g := gain a b c k s
              a*g - b*s^2*g^3 + c*s^4*g^5

private noncomputable def defect (a b c : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k+1, s => let g := gain a b c k s
              a * defect a b c k s + b*g^3 - c*s^2*g^5

private theorem gain_zero (a b c : ℝ) (k : ℕ) : gain a b c k 0 = a ^ k := by
  induction k with
  | zero => simp [gain]
  | succ k ih => simp [gain, ih, pow_succ, mul_comm]

private theorem gain_continuous (a b c : ℝ) (k : ℕ) : Continuous (gain a b c k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    change Continuous (fun s ↦ a*gain a b c k s - b*s^2*(gain a b c k s)^3 +
      c*s^4*(gain a b c k s)^5)
    fun_prop

private theorem defect_continuous (a b c : ℝ) (k : ℕ) : Continuous (defect a b c k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have hg := gain_continuous a b c k
    change Continuous (fun s ↦ a*defect a b c k s + b*(gain a b c k s)^3 -
      c*s^2*(gain a b c k s)^5)
    fun_prop

private theorem defect_factorization (a b c s : ℝ) (k : ℕ) :
    (polynomialQuintic a b c)^[k] s = s * gain a b c k s ∧
    a ^ k - gain a b c k s = s ^ 2 * defect a b c k s := by
  induction k with
  | zero => simp [gain, defect]
  | succ k ih =>
    constructor
    · rw [Function.iterate_succ_apply', ih.1]; simp only [polynomialQuintic, gain]; ring
    · simp only [pow_succ, gain, defect]
      nlinarith only [congrArg (fun x : ℝ ↦ a*x) ih.2]

private theorem defect_zero {a b c : ℝ} (ha : 1 < a) (k : ℕ) :
    defect a b c k 0 = cubicConstant a b * ((a ^ k) ^ 3 - a ^ k) := by
  induction k with
  | zero => simp [defect]
  | succ k ih =>
    simp only [defect, gain_zero, ih, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul,
      sub_zero, pow_succ a k]
    nlinarith only [congrArg (fun x : ℝ ↦ x * (a^k)^3) (cubic_identity (b := b) ha)]

/-- No smaller constant bounds the cubic error simultaneously for all inner counts,
even if the input is restricted to (0,1]. -/
theorem quintic_cubic_optimal {a b c C : ℝ} (ha : 1 < a)
    (h : ∀ k : ℕ, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      a ^ k * s - (polynomialQuintic a b c)^[k] s ≤ C * (a ^ k * s)^3) :
    cubicConstant a b ≤ C := by
  have ha₀ : 0 < a := by linarith
  have bounded (k : ℕ) : defect a b c k 0 ≤ C * (a^k)^3 := by
    apply le_of_tendsto ((defect_continuous a b c k).continuousAt.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    have hs₀ : 0 < s := hs.1
    obtain ⟨hg, hd⟩ := defect_factorization a b c s k
    have he := h k s ⟨hs₀, hs.2.le⟩
    rw [hg] at he
    apply le_of_mul_le_mul_left ?_ (pow_pos hs₀ 3)
    nlinarith only [he, congrArg (fun x : ℝ ↦ s*x) hd]
  have finiteBound (k : ℕ) : cubicConstant a b * (1 - (a⁻¹ ^ 2)^k) ≤ C := by
    apply le_of_mul_le_mul_right ?_ (pow_pos (pow_pos ha₀ k) 3)
    have hid : (a⁻¹ ^ 2)^k * (a^k)^3 = a^k := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, inv_pow]
      field_simp
    rw [mul_assoc, sub_mul, one_mul, hid, ← defect_zero (c := c) ha]
    exact bounded k
  have hi : 0 < a⁻¹ := inv_pos.mpr ha₀
  have hi' : a⁻¹ < 1 := (inv_lt_one₀ ha₀).mpr ha
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg a⁻¹)
    (show a⁻¹ ^ 2 < 1 by nlinarith [mul_pos hi (sub_pos.mpr hi')])
  simpa using le_of_tendsto' (tendsto_const_nhds.mul (tendsto_const_nhds.sub decay)) finiteBound

end MuonMargin
