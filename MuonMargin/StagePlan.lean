module

public import MuonMargin.StageMenu
public import MuonMargin.StageWord
public import MuonMargin.PhaseLaw

/-! # A data-independent stage, with every outer step strictly positive -/

@[expose] public section
open Filter Set MeasureTheory Polynomial
open scoped Topology
namespace MuonMargin

noncomputable def trialPoint {m r n b : ℕ} {δ : ℝ} (p : ℝ → ℝ)
    (A : Fin (n+1) → FMatrix m r) (ε : ℝ) (w : FMatrix m r) (a : Trial b δ) :=
  fixedPreparation p A ε b w (a.duration/(a.ndx+1:ℕ)) (a.ndx+1)

noncomputable def padError (Q : ℝ[X]) (ε h : ℝ) {b : ℕ} {δ : ℝ} (a : Trial b δ)
    (P i l : ℕ) (ξ : ℝ) (x : StageSpace b) :=
  let p (s : ℝ) := s*Q.eval (s^2)
  let y := x.2.val
  let run (t : ℝ) := polynomialRun p y.1 y.2.1 ε (wordCount b P)
    (wordStep P (a.ndx+1) i a.duration h t) l
  ‖run ξ-run 0‖

private theorem pad_uniform (Q : ℝ[X]) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (h : ℝ)
    {b : ℕ} (a : Trial b δ) (P i l : ℕ) :
    ∀ᶠ ξ in 𝓝 (0:ℝ), ∀ x, padError Q ε h a P i l ξ x < δ := by
  refine Filter.Eventually.mono ((isCompact_univ (X:=StageSpace b)).eventually_forall_of_forall_eventually
    (x₀:=(0:ℝ)) (P:=fun ξ x ↦ padError Q ε h a P i l ξ x < δ) ?_) (fun ξ hh x ↦ hh x (mem_univ _))
  intro x _
  have ct : Continuous (fun z : StageSpace b × ℝ ↦ padError Q ε h a P i l z.2 z.1) := by
    let H := Homeomorph.sigmaProdDistrib (X:=fun s : Shape b ↦ ↥(StageFiber b s)) (Y:=ℝ)
    let f := fun z : StageSpace b × ℝ ↦ padError Q ε h a P i l z.2 z.1
    have hc : Continuous (f ∘ H.symm) := by
      apply continuous_sigma
      intro s
      have inc : Continuous (fun x : StageFiber b s × ℝ ↦ x.1.val) :=
        continuous_subtype_val.comp continuous_fst
      have da (i) := (continuous_apply i).comp inc.fst
      have c (t : StageFiber b s × ℝ → ℝ) (ct : Continuous t) := continuous_word Q da inc.snd.fst
        (η:=fun j x ↦ wordStep P (a.ndx+1) i a.duration h (t x) j) (fun j ↦ by
          unfold wordStep; split
          · exact continuous_const
          · split
            · exact continuous_const
            · exact ct)
        hε (wordCount b P) l
      exact ((c Prod.snd continuous_snd).sub (c _ (continuous_const (y:=0)))).norm
    simpa [Function.comp_def] using hc.comp H.continuous
  have t := (ct.comp continuous_swap).continuousAt (x:=(0,x))
  exact t.tendsto.eventually_lt_const (by simpa [padError] using hδ)

/-- A single fixed word, with a finite law on its positive step sizes. -/
structure StagePlan (p : ℝ → ℝ) (I : ℕ → Finset ℕ) (ε μ : ℝ) (b : ℕ) (h δ : ℝ) where
  digits : ℕ
  digit_pos : 0 < digits
  law : PMF (Fin digits)
  trial : Fin digits → Trial b δ
  phase : Fin digits → ℕ
  length : ℕ
  length_pos : 0 < length
  count : ℕ → ℕ
  size : Fin digits → ℕ → ℝ
  large : ∀ j, b ≤ count j
  positive : ∀ c j, 0 < size c j
  mass : ∀ c, h ≤ elapsed (size c) length ∧ elapsed (size c) length ≤ h+2*δ
  centered : ∀ f : Trial b δ → ℕ → ℝ, (∀ a, ∑ i ∈ I a.index, f a i = 0) →
    (∫ c, f (trial c) (phase c) ∂law.toMeasure) = 0
  small : ∀ x : StageSpace b, let y := x.2.val
    (∫ c, meanError p y.1 ε μ y.2.2.2 (I (trial c).index)
      (trialPoint p y.1 ε y.2.1 (trial c)) ∂law.toMeasure) ≤ δ
  close : ∀ (x : StageSpace b) (c : Fin digits), let y := x.2.val
    let V := trialPoint p y.1 ε y.2.1 (trial c)
    ‖polynomialRun p y.1 y.2.1 ε count (size c) length -
      (V+h • polynomialUpdate p y.1 ε (phase c) V)‖ ≤ δ

theorem stagePlan_exists (Q : ℝ[X]) (I : ℕ → Finset ℕ) {ε μ M : ℝ} (hε : 0 < ε)
    (hμ : 0 < μ) (hM : 1 ≤ M) (hq : 0 < Q.eval 0)
    (hp : MapsTo (fun s : ℝ ↦ s*Q.eval (s^2)) (Ioc 0 M) (Ioc 0 M))
    (hn : ∀ k, (I k).Nonempty) (hi : ∀ k, ∀ i ∈ I k, k ≤ i)
    {E : Set ℝ} (null : volume E = 0) (ep : ∀ s ∈ E, 0 < s)
    (good : ∀ s ∈ Ioo (0:ℝ) 1, s ∉ E → Tendsto
      (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, (fun u : ℝ ↦ u*Q.eval (u^2))^[i] s) atTop (𝓝 μ))
    (b : ℕ) {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    Nonempty (StagePlan (fun s ↦ s*Q.eval (s^2)) I ε μ b h δ) := by
  classical
  obtain ⟨F,w,hw,hw1,unif⟩ := stage_menu Q I hε hμ hM hq hp hn null ep good b hδ
  obtain ⟨d,dp,a,i,ν,mem,law⟩ := paired_law w hw hw1 (fun a ↦ I a.val.index) (fun a ↦ hn a.val.index)
  let P := Finset.univ.sup (fun c : Fin d ↦ (a c).val.ndx+1)
  let L := Finset.univ.sup i
  let l := P+L+1
  have np (c) : (a c).val.ndx+1 ≤ P := Finset.le_sup (f:=fun c ↦ (a c).val.ndx+1) (Finset.mem_univ c)
  have il (c) : P+i c < l := by have hi := Finset.le_sup (f:=i) (Finset.mem_univ c); dsimp [l,L]; omega
  have bi (c) : b ≤ i c := (a c).val.large.trans (hi _ _ (mem c))
  have small := (Filter.eventually_all.mpr (fun c : Fin d ↦ pad_uniform Q hε hδ h (a c).val P (i c) l))
  have mass : ∀ᶠ ξ in 𝓝 (0:ℝ), (l:ℝ)*ξ < δ := by
    apply (continuous_const.mul continuous_id).continuousAt.tendsto.eventually_lt_const
    simpa using hδ
  have pos : ∀ᶠ ξ : ℝ in 𝓝[>] 0, 0 < ξ := self_mem_nhdsWithin
  obtain ⟨ξ,hξ,hpadd,hmass⟩ := (pos.and
    ((small.and mass).filter_mono nhdsWithin_le_nhds)).exists
  let η (c : Fin d) := wordStep P ((a c).val.ndx+1) (i c) (a c).val.duration h ξ
  refine ⟨⟨d,dp,ν,fun c ↦ (a c).val,i,l,by dsimp [l]; omega,wordCount b P,η,wordCount_ge b P,
    fun c _ ↦ wordStep_pos (a c).val.positive hh hξ (Nat.succ_pos _),?_,?_,?_,?_⟩⟩
  · intro c
    obtain ⟨low,up⟩ := word_mass (np c) (il c) (Nat.succ_pos _) hξ.le (a c).val.positive.le (h:=h)
    exact ⟨low,by linarith only [up,(a c).val.small,hmass]⟩
  · intro f hf
    rw [law (fun a i ↦ f a.val i)]; simp [hf]
  · intro x
    let e (a : F) := trialError Q I ε μ b a.val.ndx a.val.index a.val.duration x
    change (∫ c, e (a c) ∂ν.toMeasure) ≤ δ
    rw [law (fun a _ ↦ e a)]
    simpa [e,nsmul_eq_mul,← mul_assoc,Finset.card_ne_zero.mpr (hn _)] using (unif x).le
  · intro x c
    have bd := (hpadd c x).le
    unfold padError at bd
    simp only [word_at_zero _ _ _ _ _ _ (np c) (bi c) (il c)] at bd
    exact bd

end MuonMargin
