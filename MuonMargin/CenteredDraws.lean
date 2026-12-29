module

public import MuonMargin.DrawBounds
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-! # A finite-count phase with zero conditional mean -/

@[expose] public section
open Filter Set MeasureTheory
open scoped Topology
namespace MuonMargin

variable {D : ℕ → Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def partialDraw (h : ℕ → ℝ) (X : (b : ℕ) → (∀ i, D i) → D b → E)
    (b : ℕ) (ω : ∀ i, D i) := ∑ j ∈ Finset.range b, h j • X j ω (ω j)

theorem partialDraw_succ (h : ℕ → ℝ) (X : (b : ℕ) → (∀ i, D i) → D b → E)
    (b : ℕ) (ω : ∀ i, D i) :
    partialDraw h X (b+1) ω = partialDraw h X b ω+h b • X b ω (ω b) := Finset.sum_range_succ ..

theorem partialDraw_past (h : ℕ → ℝ) (X : (b : ℕ) → (∀ i, D i) → D b → E)
    (past : ∀ b c, Past b (fun ω ↦ X b ω c)) (b : ℕ) : Past b (partialDraw h X b) := by
  intro u v eq
  apply Finset.sum_congr rfl
  intro j hj
  have less := Finset.mem_range.mp hj
  have id : X j u (u j)=X j v (u j) := past j (u j) u v (fun k hk ↦ eq k (hk.trans less))
  rw [id,eq j less]

variable [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSingletonClass (D i)]
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]

theorem centered_draws_bounded (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
    (h : ℕ → ℝ) (hs : Summable (fun b ↦ (h b)^2))
    (X : (b : ℕ) → (∀ i, D i) → D b → E) (past : ∀ b c, Past b (fun ω ↦ X b ω c))
    (center : ∀ b ω v, (∫ c, inner ℝ v (X b ω c) ∂ν b) = 0)
    {C : ℝ} (bound : ∀ b ω c, ‖X b ω c‖ ≤ C) :
    ∀ᵐ ω ∂Measure.infinitePi ν, ∃ B : ℝ, ∀ b, ‖partialDraw h X b ω‖ ≤ B := by
  let z := partialDraw h X
  let V b ω := ‖z b ω‖^2
  let L b ω c := ‖z b ω+h b • X b ω c‖^2
  have pz := partialDraw_past h X past
  have pv (b) : Past b (V b) := fun u v he ↦ by simp only [V,z,pz b u v he]
  have pl (b c) : Past b (fun ω ↦ L b ω c) := fun u v he ↦ by simp only [L,z,pz b u v he,past b c u v he]
  have result := bounded_energy_draws ν V L pv pl (fun _ _ ↦ sq_nonneg _)
    (fun b ω ↦ by simp only [V,z,L,partialDraw_succ]) (fun b ↦ C^2*(h b)^2)
    (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hs.mul_left _) (by
      intro b ω
      have id (c) : L b ω c = V b ω+(2*h b)*inner ℝ (z b ω) (X b ω c)+(h b)^2*‖X b ω c‖^2 := by
        simp only [L,V,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]; ring
      have zero := center b ω (z b ω)
      simp_rw [id]
      rw [integral_add (.of_finite) (.of_finite),integral_add (.of_finite) (.of_finite),
        integral_const,integral_const_mul,zero,mul_zero,add_zero,integral_const_mul]
      simp only [probReal_univ,one_smul]
      have nonneg := integral_nonneg (μ:=ν b) (fun c ↦ sq_nonneg ‖X b ω c‖)
      have ub := integral_mono (μ:=ν b) (.of_finite) (integrable_const (C^2))
        (fun c ↦ pow_le_pow_left₀ (norm_nonneg _) (bound b ω c) 2)
      simp at ub
      exact ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) nonneg),
        add_le_add_right ((mul_le_mul_of_nonneg_left ub (sq_nonneg _)).trans_eq (mul_comm ..)) _⟩)
  filter_upwards [result] with ω hx
  obtain ⟨B,ub⟩ := hx
  exact ⟨|B|+1,fun b ↦ by have zz : ‖z b ω‖^2 ≤ B := ub b; nlinarith only [zz,le_abs_self B,sq_nonneg (‖z b ω‖-1)]⟩

end MuonMargin
