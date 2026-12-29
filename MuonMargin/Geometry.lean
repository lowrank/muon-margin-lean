module

public import MuonMargin.Model
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section
namespace MuonMargin
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

theorem norm_normalized {w : E} (hw : w ≠ 0) : ‖normalized w‖=1 := by
  rw [normalized,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

theorem inner_normalized (x w : E) : inner ℝ x (normalized w) = inner ℝ x w/‖w‖ := by
  rw [normalized,real_inner_smul_right]; ring

/-- The hypotheses identifying the Frobenius maximizer follow from ordinary strict separability. -/
theorem maxMargin_exists [FiniteDimensional ℝ E] {A : Fin (n+1) → E}
    (hsep : ∃ v : E, ∀ i, 0 < inner ℝ (A i) v) : ∃ u g, MaxMargin A u g := by
  classical
  let f (w : E) := Finset.univ.inf' Finset.univ_nonempty (fun i => inner ℝ (A i) w)
  have hcont : Continuous f := Continuous.finset_inf'_apply Finset.univ_nonempty
    (fun i _ => by fun_prop)
  have f_le (w : E) (i : Fin (n+1)) : f w ≤ inner ℝ (A i) w :=
    Finset.inf'_le _ (Finset.mem_univ i)
  have att (w : E) : ∃ i, f w = inner ℝ (A i) w := by
    obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => inner ℝ (A i) w)
    exact ⟨i,h⟩
  obtain ⟨v,hv⟩ := hsep
  have hv₀ : v ≠ 0 := by rintro rfl; simpa using hv 0
  have vmem : normalized v ∈ Metric.sphere (0:E) 1 := by
    simpa [Metric.mem_sphere,dist_zero_right] using norm_normalized hv₀
  obtain ⟨u,humax,hu⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn ⟨_,vmem⟩ hcont.continuousOn
  have hnorm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using humax
  have hg : 0 < f u := by
    apply lt_of_lt_of_le _ (hu vmem)
    obtain ⟨i,hi⟩ := att (normalized v)
    rw [hi,inner_normalized]
    exact div_pos (hv i) (norm_pos_iff.mpr hv₀)
  refine ⟨u,f u,hg,hnorm,f_le u,fun w => ?_⟩
  by_cases hw : w = 0
  · subst w; exact ⟨0,by simp⟩
  obtain ⟨i,hi⟩ := att (normalized w)
  have hm : normalized w ∈ Metric.sphere (0:E) 1 := by
    simpa [Metric.mem_sphere] using norm_normalized hw
  have hh : f (normalized w) ≤ f u := hu hm
  rw [hi,inner_normalized] at hh
  exact ⟨i,(div_le_iff₀ (norm_pos_iff.mpr hw)).1 hh⟩

/-- Uniformly near-optimal individual scores put the unit parameter near its maximizing direction. -/
theorem margin_geometry {A : Fin (n+1) → E} {u v : E} {g e : ℝ}
    (h : MaxMargin A u g) (hv : ‖v‖=1) (he : e ≤ 1)
    (hs : ∀ i, (1-e)*g ≤ inner ℝ (A i) v) : ‖v-u‖^2 ≤ 4*e := by
  obtain ⟨i,hi⟩ := h.2.2.2 (v+u)
  rw [inner_add_right] at hi
  have hup := h.2.2.1 i
  have hlow : 2-e ≤ ‖v+u‖ := by
    apply le_of_mul_le_mul_right (a:=g) _ h.1
    linarith [hs i]
  have hsquare := mul_self_le_mul_self (show 0 ≤ 2-e by linarith) hlow
  have hh := parallelogram_law_with_norm ℝ v u
  rw [hv,h.2.1] at hh
  nlinarith only [hh,hsquare,sq_nonneg e]

end MuonMargin
