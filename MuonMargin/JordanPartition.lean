module

public import MuonMargin.JordanCycle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite interval cover for the real scalar iteration. Each row records a
closed cell, a rank, a branch label, and an outward enclosure of the image.
All interval bounds and all possible transitions are checked over the rationals. -/

@[expose] public section
namespace MuonMargin.JordanPartition
open Set

structure Cell where
  lo : ℤ
  hi : ℤ
  rank : ℕ
  branch : ℕ
  imageLo : ℤ
  imageHi : ℤ
  deriving Inhabited, DecidableEq

def unit (z : ℤ) : ℚ := z / 100000000

def interval (lo hi : ℤ) : Set ℝ := Icc (unit lo : ℝ) (unit hi : ℝ)

def trap := interval 75281621 75301621

def core := interval 50000000 125000000

def inTrap (c : Cell) := decide (75281621 ≤ c.lo ∧ c.hi ≤ 75301621)

def branchLo : ℕ → ℤ
  | 1 => 78500000
  | 2 => 69100000
  | 3 => 110200000
  | _ => 50000000

def branchHi : ℕ → ℤ
  | 1 => 94200000
  | 2 => 73700000
  | 3 => 112800000
  | _ => 125000000

def successor : ℕ → ℕ
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | _ => 0

def imageCheck (c : Cell) : Bool :=
  let l := unit c.lo
  let u := unit c.hi
  let t := (l+u)/2
  let r := (u-l)/2
  let dLower := (6889:ℚ)/2000 - 3*(191/40)*u^2 + 5*(4063/2000)*l^4
  let dUpper := (6889:ℚ)/2000 - 3*(191/40)*l^2 + 5*(4063/2000)*u^4
  let D := max |dLower| |dUpper|
  let center := (6889:ℚ)/2000*t - (191/40)*t^3 + (4063/2000)*t^5
  decide (0 ≤ l ∧ l ≤ u ∧ unit c.imageLo ≤ center-D*r ∧ center+D*r ≤ unit c.imageHi)

def branchCheck (c : Cell) := decide (c.branch ≤ 3 ∧
  branchLo c.branch ≤ c.lo ∧ c.hi ≤ branchHi c.branch)

def transitionCheck (c b : Cell) :=
  inTrap c || decide (c.imageHi < b.lo ∨ b.hi < c.imageLo ∨ b.rank < c.rank ∨
    (b.rank = c.rank ∧ 1 ≤ c.branch ∧ b.branch = successor c.branch))

def covers (top : ℤ) : ℤ → List Cell → Bool
  | _, [] => false
  | bottom, c::cs => decide (c.lo ≤ bottom) && (decide (top ≤ c.hi) || covers top c.hi cs)

theorem unit_mono {i j : ℤ} (h : i ≤ j) : (unit i : ℝ) ≤ (unit j : ℝ) := by
  unfold unit
  push_cast
  gcongr

theorem unit_lt {i j : ℤ} (h : i < j) : (unit i : ℝ) < (unit j : ℝ) := by
  unfold unit
  push_cast
  gcongr

theorem covers_sound {l u : ℤ} {cs : List Cell} (h : covers u l cs = true)
    {x : ℝ} (hx : x ∈ interval l u) : ∃ c ∈ cs, x ∈ interval c.lo c.hi := by
  induction cs generalizing l with
  | nil => simp [covers] at h
  | cons c cs ih =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    by_cases hhi : x ≤ (unit c.hi : ℝ)
    · exact ⟨c, List.mem_cons_self, (unit_mono h.1).trans hx.1, hhi⟩
    · rcases h.2 with h | h
      · exact False.elim (hhi (hx.2.trans (unit_mono h)))
      · obtain ⟨b,hb,hm⟩ := ih h ⟨le_of_not_ge hhi,hx.2⟩
        exact ⟨b,List.mem_cons_of_mem c hb,hm⟩

theorem image_sound {c : Cell} (h : imageCheck c = true) :
    MapsTo quintic (interval c.lo c.hi) (interval c.imageLo c.imageHi) := by
  let l := unit c.lo
  let u := unit c.hi
  let t := (l+u)/2
  let r := (u-l)/2
  let dLower := (6889:ℚ)/2000 - 3*(191/40)*u^2 + 5*(4063/2000)*l^4
  let dUpper := (6889:ℚ)/2000 - 3*(191/40)*l^2 + 5*(4063/2000)*u^4
  let d := max |dLower| |dUpper|
  let y := (unit c.imageLo+unit c.imageHi)/2
  let R := (unit c.imageHi-unit c.imageLo)/2
  let v := (6889:ℚ)/2000*t - (191/40)*t^3 + (4063/2000)*t^5
  change decide (0 ≤ l ∧ l ≤ u ∧ unit c.imageLo ≤ v-d*r ∧ v+d*r ≤ unit c.imageHi) = true at h
  obtain ⟨hl,hu,h₁,h₂⟩ := of_decide_eq_true h
  have hd : 0 ≤ d := (abs_nonneg dLower).trans (le_max_left ..)
  let D : NNReal := ⟨(d:ℝ), by exact_mod_cast hd⟩
  have left : t-r = l := by dsimp [t,r]; ring
  have right : t+r = u := by dsimp [t,r]; ring
  have low : -d ≤ dLower := by dsimp [d]; linarith [neg_le_abs dLower, le_max_left |dLower| |dUpper|]
  have up : dUpper ≤ d := (le_abs_self _).trans (le_max_right ..)
  have dist : |v-y|+d*r ≤ R := by
    apply (le_sub_iff_add_le.mp ?_)
    apply abs_le.mpr
    dsimp [y,R]
    constructor <;> linarith
  have lowerR : ((-d : ℚ) : ℝ) ≤ (dLower:ℝ) := by exact_mod_cast low
  have upperR : (dUpper:ℝ) ≤ (d:ℝ) := by exact_mod_cast up
  have distR : ((|v-y|+d*r : ℚ) : ℝ) ≤ (R:ℝ) := by exact_mod_cast dist
  dsimp only [dLower] at lowerR
  dsimp only [dUpper] at upperR
  dsimp only [v] at distR
  push_cast at lowerR upperR distR
  have leftR : (t:ℝ)-(r:ℝ) = (l:ℝ) := by rw [← Rat.cast_sub,left]
  have rightR : (t:ℝ)+(r:ℝ) = (u:ℝ) := by rw [← Rat.cast_add,right]
  have bnd := (quintic_box (a := slope) (b := 191/40) (c := 4063/2000)
      (x := (t:ℝ)) (r := (r:ℝ)) (y := (y:ℝ)) (R := (R:ℝ)) (D := D)
      (by exact_mod_cast (show 0 ≤ r by dsimp [r]; linarith))
      (by exact_mod_cast (show 0 ≤ t-r by rw [left]; exact hl)) (by norm_num) (by norm_num)
      (by change -(d:ℝ) ≤ _; rw [rightR,leftR]; exact lowerR)
      (by change _ ≤ (d:ℝ); rw [leftR,rightR]; exact upperR)
      (by change |polynomialQuintic slope _ _ (t:ℝ) - (y:ℝ)| + (d:ℝ)*(r:ℝ) ≤ (R:ℝ)
          exact distR)).1
  intro x hx
  have hxr : x ∈ box (t:ℝ) (r:ℝ) := by
    change (t:ℝ)-(r:ℝ) ≤ x ∧ x ≤ (t:ℝ)+(r:ℝ)
    rw [← Rat.cast_sub, ← Rat.cast_add, left, right]
    exact hx
  have out := bnd hxr
  have a : y-R = unit c.imageLo := by dsimp [y,R]; ring
  have b : y+R = unit c.imageHi := by dsimp [y,R]; ring
  change (y:ℝ)-(R:ℝ) ≤ quintic x ∧ quintic x ≤ (y:ℝ)+(R:ℝ) at out
  rwa [← Rat.cast_sub, ← Rat.cast_add,a,b] at out

def cells : List Cell := [
  ⟨50000000, 67900000, 91, 0, 97096804, 142295532⟩,
  ⟨67900000, 68100000, 38, 0, 113517399, 113725362⟩,
  ⟨68100000, 68150000, 30, 0, 113469311, 113520513⟩,
  ⟨68150000, 68175000, 18, 0, 113443986, 113469549⟩,
  ⟨68175000, 68187500, 10, 0, 113431274, 113444046⟩,
  ⟨68187500, 68193750, 2, 0, 113424906, 113431290⟩,
  ⟨68193750, 68200000, 6, 0, 113418526, 113424913⟩,
  ⟨68200000, 68225000, 14, 0, 113392940, 113418586⟩,
  ⟨68225000, 68300000, 22, 0, 113315694, 113393489⟩,
  ⟨68300000, 68500000, 26, 0, 113106342, 113319694⟩,
  ⟨68500000, 68700000, 30, 0, 112896863, 113112875⟩,
  ⟨68700000, 69000000, 34, 0, 112574058, 112907959⟩,
  ⟨69000000, 69100000, 38, 0, 112472358, 112581659⟩,
  ⟨69100000, 69550000, 42, 2, 111965552, 112491605⟩,
  ⟨69550000, 69606250, 46, 2, 111918178, 111981140⟩,
  ⟨69606250, 69887500, 50, 2, 111597262, 111925708⟩,
  ⟨69887500, 70078125, 54, 2, 111384181, 111606689⟩,
  ⟨70078125, 70156250, 58, 2, 111297212, 111387556⟩,
  ⟨70156250, 70312500, 62, 2, 111116066, 111299958⟩,
  ⟨70312500, 70468750, 66, 2, 110934870, 111120248⟩,
  ⟨70468750, 70546875, 70, 2, 110845161, 110937354⟩,
  ⟨70546875, 70625000, 74, 2, 110753656, 110846214⟩,
  ⟨70625000, 70703125, 78, 2, 110661790, 110754711⟩,
  ⟨70703125, 70742187, 82, 2, 110616085, 110662417⟩,
  ⟨70742187, 71132812, 84, 2, 110138457, 110630594⟩,
  ⟨71132812, 71171875, 80, 2, 110103456, 110150769⟩,
  ⟨71171875, 71250000, 76, 2, 110008736, 110104159⟩,
  ⟨71250000, 71328125, 72, 2, 109914034, 110009808⟩,
  ⟨71328125, 71484375, 68, 2, 109722107, 109916852⟩,
  ⟨71484375, 71640625, 64, 2, 109530279, 109726417⟩,
  ⟨71640625, 71718750, 60, 2, 109435347, 109532852⟩,
  ⟨71718750, 72031250, 56, 2, 109038750, 109445225⟩,
  ⟨72031250, 72187500, 52, 2, 108848225, 109049140⟩,
  ⟨72187500, 72500000, 48, 2, 108445082, 108859714⟩,
  ⟨72500000, 72800000, 44, 2, 108059657, 108462015⟩,
  ⟨72800000, 73175000, 40, 2, 107566224, 108081050⟩,
  ⟨73175000, 73700000, 36, 2, 106857847, 107605492⟩,
  ⟨73700000, 74025000, 32, 0, 106434521, 106892245⟩,
  ⟨74025000, 74593750, 28, 0, 105636713, 106476332⟩,
  ⟨74593750, 75008800, 24, 0, 105072730, 105683011⟩,
  ⟨75008800, 75213415, 20, 0, 104797167, 105092597⟩,
  ⟨75213415, 75262918, 12, 0, 104730987, 104801247⟩,
  ⟨75262918, 75281621, 4, 0, 104704788, 104731249⟩,
  ⟨75281621, 75301621, 0, 0, 104676545, 104704863⟩,
  ⟨75301621, 75353145, 8, 0, 104603512, 104676856⟩,
  ⟨75353145, 75404669, 16, 0, 104530574, 104604030⟩,
  ⟨75404669, 75713816, 28, 0, 104082016, 104540668⟩,
  ⟨75713816, 76400810, 36, 0, 103055092, 104139935⟩,
  ⟨76400810, 78500000, 86, 0, 99533631, 103568497⟩,
  ⟨78500000, 88750000, 88, 1, 71478472, 112289210⟩,
  ⟨88750000, 94200000, 88, 1, 71626471, 87787097⟩,
  ⟨94200000, 94600000, 37, 0, 75488833, 76039636⟩,
  ⟨94600000, 98750000, 87, 0, 68151627, 78069004⟩,
  ⟨98750000, 101250000, 85, 0, 68122756, 72077244⟩,
  ⟨101250000, 102812500, 51, 0, 68092815, 69690684⟩,
  ⟨102812500, 103750000, 35, 0, 68135371, 68721949⟩,
  ⟨103750000, 104140625, 27, 0, 68214864, 68340786⟩,
  ⟨104140625, 104492187, 23, 0, 68179985, 68267588⟩,
  ⟨104492187, 104589843, 15, 0, 68196229, 68207586⟩,
  ⟨104589843, 104667968, 7, 0, 68191914, 68199288⟩,
  ⟨104667968, 104707031, 3, 0, 68190744, 68193469⟩,
  ⟨104707031, 104731444, 3, 0, 68189734, 68191171⟩,
  ⟨104731444, 104882812, 11, 0, 68179716, 68193779⟩,
  ⟨104882812, 105234375, 19, 0, 68158087, 68208549⟩,
  ⟨105234375, 105468750, 15, 0, 68175435, 68210372⟩,
  ⟨105468750, 105937500, 23, 0, 68152983, 68295133⟩,
  ⟨105937500, 106562500, 27, 0, 68170591, 68461772⟩,
  ⟨106562500, 107187500, 31, 0, 68305554, 68671575⟩,
  ⟨107187500, 107812500, 35, 0, 68513299, 68956880⟩,
  ⟨107812500, 108125000, 39, 0, 68864486, 69076062⟩,
  ⟨108125000, 108750000, 43, 0, 68967301, 69532408⟩,
  ⟨108750000, 108906250, 47, 0, 69455737, 69579461⟩,
  ⟨108906250, 109218750, 51, 0, 69551874, 69835569⟩,
  ⟨109218750, 109453125, 55, 0, 69804579, 70023636⟩,
  ⟨109453125, 109609375, 59, 0, 70007682, 70155284⟩,
  ⟨109609375, 109765625, 63, 0, 70144909, 70297940⟩,
  ⟨109765625, 109921875, 67, 0, 70287531, 70446036⟩,
  ⟨109921875, 110025000, 71, 0, 70438934, 70544224⟩,
  ⟨110025000, 110106250, 75, 0, 70540646, 70624538⟩,
  ⟨110106250, 110181250, 79, 0, 70621942, 70700513⟩,
  ⟨110181250, 110200000, 83, 0, 70699379, 70718770⟩,
  ⟨110200000, 110595312, 84, 3, 70680458, 71172353⟩,
  ⟨110595312, 110631250, 81, 3, 71142790, 71183726⟩,
  ⟨110631250, 110703125, 77, 3, 71182211, 71266107⟩,
  ⟨110703125, 110775000, 73, 3, 71263862, 71348971⟩,
  ⟨110775000, 110918750, 69, 3, 71342889, 71521262⟩,
  ⟨110918750, 111062500, 65, 3, 71512241, 71695532⟩,
  ⟨111062500, 111206250, 61, 3, 71686485, 71874728⟩,
  ⟨111206250, 111350000, 57, 3, 71865654, 72058887⟩,
  ⟨111350000, 111493750, 53, 3, 72049787, 72248046⟩,
  ⟨111493750, 111781250, 49, 3, 72223279, 72653328⟩,
  ⟨111781250, 111925000, 45, 3, 72632325, 72845881⟩,
  ⟨111925000, 112212500, 41, 3, 72820871, 73282006⟩,
  ⟨112212500, 112537500, 37, 3, 73239026, 73791209⟩,
  ⟨112537500, 112762500, 33, 3, 73757751, 74145893⟩,
  ⟨112762500, 113075000, 29, 0, 74110695, 74684217⟩,
  ⟨113075000, 113281250, 25, 0, 74654086, 75036816⟩,
  ⟨113281250, 113384375, 21, 0, 75025714, 75216473⟩,
  ⟨113384375, 113414453, 13, 0, 75214152, 75269319⟩,
  ⟨113414453, 113423046, 5, 0, 75269122, 75284843⟩,
  ⟨113423046, 113431640, 1, 0, 75284808, 75300551⟩,
  ⟨113431640, 113453125, 9, 0, 75300414, 75339984⟩,
  ⟨113453125, 113487500, 17, 0, 75339581, 75403351⟩,
  ⟨113487500, 113625000, 29, 0, 75398130, 75662920⟩,
  ⟨113625000, 113900000, 37, 0, 75639148, 76201662⟩,
  ⟨113900000, 116250000, 89, 0, 74669670, 82685538⟩,
  ⟨116250000, 122500000, 89, 0, 69620189, 113114126⟩,
  ⟨122500000, 125000000, 90, 0, 102486227, 119352805⟩]

set_option maxRecDepth 8192 in
theorem checked_images : cells.all imageCheck = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem checked_branches : cells.all branchCheck = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem checked_transitions : cells.all (fun c ↦ cells.all (transitionCheck c)) = true := by
  decide +kernel

theorem checked_cover : covers 125000000 50000000 cells = true := by decide +kernel

end MuonMargin.JordanPartition
