module

public import MuonMargin.Selection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Filter
open scoped Topology
namespace MuonMargin
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n r : ℕ}

private theorem small_threshold {m R D : ℝ} (hm : 0 < m) (hR : 0 < R) (r : ℕ) :
    ∃ b > (0:ℝ), ∀ q, 0 < q → q ≤ b → q*R ≤ 1 ∧ m*q/2 ≤ 1/8 ∧
      (r+1:ℕ)*R^2*(Real.exp (D+1)*q)^2 ≤ 1/16 := by
  let s : ℝ := (r+1:ℕ)
  let e := Real.exp (D+1)
  have hp : 0 < s := by dsimp [s]; positivity
  have hp' : 1 ≤ s := by dsimp [s]; exact_mod_cast Nat.succ_pos r
  have hep : 0 < e := Real.exp_pos _
  refine ⟨min (1/R) (min (1/(4*m)) (1/(4*s*R*e))),?_,?_⟩
  · exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  intro q hq hb
  obtain ⟨h₁,hb'⟩ := le_min_iff.1 hb
  obtain ⟨h₂,h₃⟩ := le_min_iff.1 hb'
  have x₁ := (le_div_iff₀ hR).1 h₁
  have x₂ := (le_div_iff₀ (show 0<4*m by positivity)).1 h₂
  have x₃ := (le_div_iff₀ (show 0<4*s*R*e by positivity)).1 h₃
  have hsq := mul_self_le_mul_self (show 0 ≤ q*(4*s*R*e) by positivity) x₃
  have hmono := mul_le_mul_of_nonneg_right hp' (show 0 ≤ s*R^2*(e*q)^2 by positivity)
  refine ⟨x₁,by linarith,?_⟩
  change s*R^2*(e*q)^2 ≤ 1/16
  nlinarith only [hsq,hmono]

/-- The main large-dilation estimate in a real inner-product space.
The constants are uniform in the data scale; the late-time cutoff may depend on it. -/
theorem frobenius_dilation (P : Components E (r+1)) {A : Fin (n+1) → E} {u : E} {g : ℝ}
    (hmarg : MaxMargin A u g) (w₀ : E) {ε D v : ℝ} (he : 0 < ε) (hD : 0 ≤ D) (hv : 0 < v)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : BoundedRise K η D v) :
    ∃ C > (0:ℝ), ∀ᶠ α : ℝ in atTop,
      let w := run P A w₀ α ε K η
      Tendsto (fun t => loss A α (w t)) atTop (𝓝 0) ∧
      ∀ᶠ t in atTop, ‖normalized (w t)-u‖ ≤ C/α := by
  let R := 1+∑ i, ‖A i‖
  have hn := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => norm_nonneg (A i))
  have hRp : 0 < R := by dsimp [R]; linarith
  have hR (i) : ‖A i‖ ≤ R := by
    dsimp [R]; linarith [Finset.single_le_sum (fun j _ => norm_nonneg (A j)) (Finset.mem_univ i)]
  let m := g/(r+1:ℕ)
  have hm : 0 < m := div_pos hmarg.1 (by positivity)
  let M := 12*v/m^2
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨b,hb,hsmall⟩ := small_threshold (D:=D) hm hRp r
  let e := Real.exp (D+1)
  have hep : 0 < e := Real.exp_pos _
  refine ⟨5*((r+1:ℕ):ℝ)*R*e*M,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (M/b))] with α hα
  obtain ⟨h₁,h₂⟩ := max_le_iff.1 hα
  have hαp : 0 < α := by linarith
  let q := M/α
  have hq : 0 < q := div_pos hM hαp
  have hqb : q ≤ b := (div_le_iff₀ hαp).2 (by linarith [(div_le_iff₀ hb).1 h₂])
  obtain ⟨hqr,hmq,hθ⟩ := hsmall q hq hqb
  have hs : 12*v ≤ α*m^2*q := by
    dsimp [q,M]; exact le_of_eq (by field_simp)
  have hcap := sample_amplification (w₀:=w₀) P hmarg hR hαp he hD hv hq hqr hmq hs hη hz hin hg
  have res := selection_from_cap P hmarg hR hαp he (mul_pos hep hq) hθ hη hz hin hcap
  refine ⟨res.1,?_⟩
  filter_upwards [res.2] with t ht
  convert ht using 1; dsimp [e,q]; ring

/-- If arbitrarily small rise rates have a common additive allowance, the actual
normalized matrices converge to the Frobenius max-margin at every fixed scale. -/
theorem frobenius_slow (P : Components E (r+1)) {A : Fin (n+1) → E} {u : E} {g : ℝ}
    (hmarg : MaxMargin A u g) (w₀ : E) {α ε D : ℝ} (hα : 0 < α) (he : 0 < ε) (hD : 0 ≤ D)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : ∀ v > (0:ℝ), BoundedRise K η D v) :
    let w := run P A w₀ α ε K η
    Tendsto (fun t => loss A α (w t)) atTop (𝓝 0) ∧
      Tendsto (fun t => normalized (w t)) atTop (𝓝 u) := by
  let R := 1+∑ i, ‖A i‖
  have hn := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => norm_nonneg (A i))
  have hRp : 0 < R := by dsimp [R]; linarith
  have hR (i) : ‖A i‖ ≤ R := by
    dsimp [R]; linarith [Finset.single_le_sum (fun j _ => norm_nonneg (A j)) (Finset.mem_univ i)]
  let w := run P A w₀ α ε K η
  let m := g/(r+1:ℕ)
  have hm : 0 < m := div_pos hmarg.1 (by positivity)
  obtain ⟨b,hb,hsmall⟩ := small_threshold (D:=D) hm hRp r
  let C := 5*((r+1:ℕ):ℝ)*R*Real.exp (D+1)
  have hC : 0 < C := by dsimp [C]; positivity
  have per (q : ℝ) (hq : 0 < q) (hqb : q ≤ b) :
      Tendsto (fun t => loss A α (w t)) atTop (𝓝 0) ∧
        ∀ᶠ t in atTop, ‖normalized (w t)-u‖ ≤ C*q := by
    let v := α*m^2*q/12
    have hv : 0 < v := by dsimp [v]; positivity
    obtain ⟨hqr,hmq,hθ⟩ := hsmall q hq hqb
    have hs : 12*v ≤ α*m^2*q := by dsimp [v]; linarith
    have cap := sample_amplification (w₀:=w₀) P hmarg hR hα he hD hv hq hqr hmq hs hη hz hin (hg v hv)
    have res := selection_from_cap P hmarg hR hα he (mul_pos (Real.exp_pos _) hq) hθ hη hz hin cap
    refine ⟨res.1,?_⟩
    filter_upwards [res.2] with t ht
    convert ht using 1; dsimp [C]; ring
  refine ⟨(per b hb le_rfl).1,Metric.tendsto_nhds.2 ?_⟩
  intro ε₀ hε₀
  let q := min b (ε₀/(2*C))
  have hq : 0 < q := lt_min hb (div_pos hε₀ (by positivity))
  have hl := (le_div_iff₀ (show 0<2*C by positivity)).1 (min_le_right b (ε₀/(2*C)))
  filter_upwards [(per q hq (min_le_left _ _)).2] with t ht
  rw [dist_eq_norm]
  change q*(2*C) ≤ ε₀ at hl
  linarith

/-- A concrete rectangular-matrix version, starting with nothing beyond strict separability. -/
theorem matrix_dilation {m n r : ℕ} (A : Fin (n+1) → FMatrix m (r+1))
    (hsep : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m (r+1))
    {ε D v : ℝ} (he : 0 < ε) (hD : 0 ≤ D) (hv : 0 < v)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : BoundedRise K η D v) :
    ∃ u g, MaxMargin A u g ∧ ∃ C > (0:ℝ), ∀ᶠ α : ℝ in atTop,
      let w := run (matrixComponents m (r+1)) A w₀ α ε K η
      Tendsto (fun t => loss A α (w t)) atTop (𝓝 0) ∧
      ∀ᶠ t in atTop, ‖normalized (w t)-u‖ ≤ C/α := by
  obtain ⟨u,g,h⟩ := maxMargin_exists hsep
  exact ⟨u,g,h,frobenius_dilation _ h w₀ he hD hv hη hz hin hg⟩

theorem matrix_slow {m n r : ℕ} (A : Fin (n+1) → FMatrix m (r+1))
    (hsep : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m (r+1))
    {α ε D : ℝ} (hα : 0 < α) (he : 0 < ε) (hD : 0 ≤ D)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : ∀ v > (0:ℝ), BoundedRise K η D v) :
    ∃ u g, MaxMargin A u g ∧
      let w := run (matrixComponents m (r+1)) A w₀ α ε K η
      Tendsto (fun t => loss A α (w t)) atTop (𝓝 0) ∧
        Tendsto (fun t => normalized (w t)) atTop (𝓝 u) := by
  obtain ⟨u,g,h⟩ := maxMargin_exists hsep
  exact ⟨u,g,h,frobenius_slow _ h w₀ hα he hD hη hz hin hg⟩

end MuonMargin
