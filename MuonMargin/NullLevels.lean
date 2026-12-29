module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Real analytic curves and exceptional scalar levels

Near a regular zero the time coordinate is Lipschitz as a function of the level.
Multiple zeros are covered by applying this to the first nonzero time derivative. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace MuonMargin

private theorem null_projection_of_chord {S : Set (ℝ × ℝ)} {E : Set ℝ}
    (null : volume E = 0) (levels : ∀ x ∈ S, x.2 ∈ E) {K : NNReal}
    (chord : ∀ x ∈ S, ∀ y ∈ S, dist x.1 y.1 ≤ K*dist x.2 y.2) :
    volume (Prod.fst '' S) = 0 := by
  classical
  let T := Prod.snd '' S
  let f (s : ℝ) := if h : s ∈ T then (Classical.choose h).1 else 0
  have root (s : ℝ) (h : s ∈ T) : (f s,s) ∈ S := by
    have hh := Classical.choose_spec h
    have eq : (f s,s) = Classical.choose h := Prod.ext (by simp [f,h]) hh.2.symm
    rw [eq]; exact hh.1
  have hl : LipschitzOnWith K f T := LipschitzOnWith.of_dist_le_mul
    (fun s hs v hv ↦ chord _ (root s hs) _ (root v hv))
  have cover : Prod.fst '' S ⊆ f '' T := by
    rintro _ ⟨⟨t,s⟩,hs,rfl⟩
    have mem : s ∈ T := ⟨_,hs,rfl⟩
    refine ⟨s,mem,?_⟩
    have h := chord (f s,s) (root s mem) (t,s) hs
    simpa using h
  have vol : volume T = 0 := measure_mono_null (by rintro _ ⟨x,hx,rfl⟩; exact levels x hx) null
  have le := hl.hausdorffMeasure_image_le (d:=1) (by norm_num)
  rw [hausdorffMeasure_real,vol,mul_zero] at le
  exact measure_mono_null cover (nonpos_iff_eq_zero.mp le)

private theorem null_projection_of_local_chords {S : Set (ℝ × ℝ)} {E : Set ℝ}
    (null : volume E = 0) (levels : ∀ x ∈ S, x.2 ∈ E)
    (localBound : ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∃ K : NNReal,
      ∀ y ∈ S ∩ U, ∀ z ∈ S ∩ U, dist y.1 z.1 ≤ K*dist y.2 z.2) :
    volume (Prod.fst '' S) = 0 := by
  classical
  choose U hU K hc using localBound
  obtain ⟨T,hT,cover⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hU
  apply measure_mono_null (t := ⋃ x ∈ T, Prod.fst '' (S ∩ U x x.2))
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hw⟩ := mem_iUnion₂.mp (cover hx)
    exact mem_iUnion₂.mpr ⟨y,hy,x,⟨hx,hw⟩,rfl⟩
  · exact (measure_biUnion_null_iff hT).mpr (fun x _ ↦
      null_projection_of_chord null (fun y hy ↦ levels y hy.1) (hc x x.2))

private theorem real_chord {f d : ℝ → ℝ} {I : Set ℝ} [OrdConnected I]
    (hf : ∀ x ∈ I, HasDerivAt f (d x) x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    ∃ x ∈ I, |f a - f b| = |d x| * |a-b| := by
  have increasing {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (lt : u < v) :
      ∃ x ∈ I, |f v-f u| = |d x| * |v-u| := by
    have incl := I.Icc_subset hu hv
    have cont : ContinuousOn f (Icc u v) := fun t ht ↦ (hf t (incl ht)).continuousAt.continuousWithinAt
    obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope f d lt cont
      (fun t ht ↦ hf t (incl (Ioo_subset_Icc_self ht)))
    refine ⟨x,incl (Ioo_subset_Icc_self hx),?_⟩
    rw [← abs_mul,(eq_div_iff (sub_ne_zero.mpr lt.ne')).mp h]
  rcases lt_trichotomy a b with h | rfl | h
  · simpa only [abs_sub_comm (f a) (f b),abs_sub_comm a b] using! increasing ha hb h
  · exact ⟨a,ha,by simp⟩
  · exact increasing hb ha h

private theorem regular_null_projection (G A B : ℝ → ℝ → ℝ) {E : Set ℝ} (null : volume E = 0)
    (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B))
    (h₁ : ∀ t s, HasDerivAt (G · s) (A t s) t)
    (h₂ : ∀ t s, HasDerivAt (G t) (B t s) s) :
    volume (Prod.fst '' {x : ℝ × ℝ | x.2 ∈ E ∧ G x.1 x.2 = 0 ∧ A x.1 x.2 ≠ 0}) = 0 := by
  apply null_projection_of_local_chords null (fun _ h ↦ h.1)
  rintro ⟨t,s⟩ ⟨_,_,hne⟩
  let c := |A t s|/2
  let b := |B t s|+1
  have cp : 0 < c := half_pos (abs_pos.mpr hne)
  have bp : 0 ≤ b := by dsimp [b]; positivity
  have loc : {x : ℝ × ℝ | c < |A x.1 x.2| ∧ |B x.1 x.2| < b} ∈ 𝓝 (t,s) :=
    ((hA.abs.continuousAt.tendsto.eventually_const_lt
      (show c < |A t s| by dsimp [c]; linarith [abs_pos.mpr hne])).and
     (hB.abs.continuousAt.tendsto.eventually_lt_const (show |B t s| < b by dsimp [b]; linarith)))
  obtain ⟨U,hU,V,hV,inside⟩ := mem_nhds_prod_iff.mp loc
  obtain ⟨a₁,a₂,⟨ta,tb⟩,IU⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨b₁,b₂,⟨sa,sb⟩,JV⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  let I := Ioo a₁ a₂
  let J := Ioo b₁ b₂
  have ctrl {u v : ℝ} (hu : u ∈ I) (hv : v ∈ J) : c < |A u v| ∧ |B u v| < b :=
    inside (a := (u,v)) ⟨IU hu,JV hv⟩
  refine ⟨I ×ˢ J, IsOpen.mem_nhds (isOpen_Ioo.prod isOpen_Ioo) ⟨⟨ta,tb⟩,⟨sa,sb⟩⟩,
    ⟨b/c,div_nonneg bp cp.le⟩,?_⟩
  rintro ⟨u,v⟩ ⟨⟨_,hu,_⟩,huI,hvJ⟩ ⟨u',v'⟩ ⟨⟨_,hu',_⟩,huI',hvJ'⟩
  obtain ⟨x,hx,hx'⟩ := real_chord (I:=I) (fun x _ ↦ h₁ x v) huI huI'
  obtain ⟨y,hy,hy'⟩ := real_chord (I:=J) (fun y _ ↦ h₂ u' y) hvJ hvJ'
  change dist u u' ≤ b/c*dist v v'
  rw [Real.dist_eq,Real.dist_eq]
  have lv := mul_le_mul_of_nonneg_right (ctrl hx hvJ).1.le (abs_nonneg (u-u'))
  have uv := mul_le_mul_of_nonneg_right (ctrl huI' hy).2.le (abs_nonneg (v-v'))
  rw [hu,zero_sub,abs_neg] at hx'
  rw [hu',sub_zero] at hy'
  rw [div_mul_eq_mul_div, le_div_iff₀ cp]
  linarith

private noncomputable def timeJet (F : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => F
  | k+1 => fun x ↦ fderiv ℝ (timeJet F k) x (1,0)

private theorem analytic_jet {F : ℝ × ℝ → ℝ} (ha : ∀ x, AnalyticAt ℝ F x)
    (k : ℕ) (x : ℝ × ℝ) : AnalyticAt ℝ (timeJet F k) x := by
  induction k with
  | zero => exact ha x
  | succ k ih =>
    exact (ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ)).analyticAt _ |>.comp ih.fderiv

private theorem time_slope {F : ℝ × ℝ → ℝ} {t s : ℝ} (ha : AnalyticAt ℝ F (t,s)) :
    HasDerivAt (fun a ↦ F (a,s)) (fderiv ℝ F (t,s) (1,0)) t := by
  exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))

private theorem level_slope {F : ℝ × ℝ → ℝ} {t s : ℝ} (ha : AnalyticAt ℝ F (t,s)) :
    HasDerivAt (fun a ↦ F (t,a)) (fderiv ℝ F (t,s) (0,1)) s := by
  exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))

private theorem timeJet_slice {F : ℝ × ℝ → ℝ} (ha : ∀ x, AnalyticAt ℝ F x) (s : ℝ)
    (k : ℕ) : (fun t ↦ timeJet F k (t,s)) = iteratedDeriv k (fun t ↦ F (t,s)) := by
  induction k with
  | zero => simp [timeJet]
  | succ k ih =>
    rw [iteratedDeriv_succ,← ih]; funext t
    exact (time_slope (analytic_jet ha k (t,s))).deriv.symm

/-- On a jointly real-analytic characteristic equation, a null set of levels
has a null projection onto the time axis provided no one such level is a root
at every time. This includes zeros of arbitrary finite multiplicity. -/
theorem analytic_null_levels (F : ℝ × ℝ → ℝ) (ha : ∀ x, AnalyticAt ℝ F x)
    {E : Set ℝ} (null : volume E = 0) (nonconstant : ∀ s ∈ E, ∃ t, F (t,s) ≠ 0) :
    volume {t | ∃ s ∈ E, F (t,s) = 0} = 0 := by
  let S (k : ℕ) : Set (ℝ × ℝ) := {x | x.2 ∈ E ∧ timeJet F k x = 0 ∧ timeJet F (k+1) x ≠ 0}
  have reg (k : ℕ) : volume (Prod.fst '' S k) = 0 := by
    let G := timeJet F k
    let A (t s : ℝ) := fderiv ℝ G (t,s) (1,0)
    let B (t s : ℝ) := fderiv ℝ G (t,s) (0,1)
    apply regular_null_projection (fun t s ↦ G (t,s)) A B null
    · apply continuous_iff_continuousAt.mpr
      exact fun x ↦ (analytic_jet ha (k+1) x).continuousAt
    · apply continuous_iff_continuousAt.mpr
      exact fun x ↦ ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)).analyticAt _ |>.comp
        (analytic_jet ha k x).fderiv).continuousAt
    · exact fun t s ↦ time_slope (analytic_jet ha k (t,s))
    · exact fun t s ↦ level_slope (analytic_jet ha k (t,s))
  apply measure_mono_null (t := ⋃ k, Prod.fst '' S k) _ (measure_iUnion_null reg)
  rintro t ⟨s,hs,root⟩
  let f (u : ℝ) := F (u,s)
  have af (t : ℝ) : AnalyticAt ℝ f t :=
    (ha (t,s)).comp (f := fun u : ℝ ↦ (u,s)) ((analyticAt_id (𝕜:=ℝ) (z:=t)).prod analyticAt_const)
  have finite : analyticOrderAt f t ≠ ⊤ := by
    intro flat
    have global : AnalyticOnNhd ℝ f univ := fun x _ ↦ af x
    have ident := global.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ t) (analyticOrderAt_eq_top.mp flat)
    obtain ⟨v,hv⟩ := nonconstant s hs
    exact hv (ident (mem_univ v))
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp finite
  obtain ⟨lower,leading⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (af t)).mp hn.symm
  cases n with
  | zero => exact (leading (by simpa [f] using root)).elim
  | succ k =>
    refine mem_iUnion.mpr ⟨k,(t,s),⟨hs,?_,?_⟩,rfl⟩
    · exact (congrFun (timeJet_slice ha s k) t).trans (lower k (Nat.lt_succ_self k))
    · rw [show timeJet F (k+1) (t,s) = _ from congrFun (timeJet_slice ha s (k+1)) t]
      exact leading

end MuonMargin
