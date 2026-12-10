import Toromi.LifetimeSearch
import Toromi.LifetimeTrialCode

namespace Toromi.Lifetime
open Sobolev PeriodicStability SuccessorProcedure GlobalControl Approximation Arithmetic
section

theorem exists_precision {ε : ℚ} (he : 0 < ε) : ∃ n : ℕ, precision n < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  refine ⟨n,(div_lt_iff₀ (by positivity : 0 < (n:ℚ)+1)).mpr ?_⟩
  have b := (div_lt_iff₀ he).mp hn
  linarith

/-- Either small terminal mass or small final multiplier gives an accepted
finite rational trial at sufficiently fine arithmetic precision. -/
theorem short_trial (b : Table) {ε : ℚ} (he : 0 < ε) :
    ∃ (P : Table) (h : ℚ) (hp : 0 < h) (n : ℕ), (trialInterval b P h hp.le n).width < ε := by
  let δ := ε/100
  have dp : 0 < δ := div_pos he (by norm_num)
  obtain ⟨n,prec⟩ := exists_precision dp
  have dpos : (0:ℝ) < δ := by exact_mod_cast dp
  have pp : (precision n:ℝ) < δ := by exact_mod_cast prec
  have deq : (δ:ℝ) = (ε:ℝ)/100 := by simp [δ]
  let a := b.state 0
  cases l : PeriodicIVP.flow.limit a with
  | none =>
    obtain ⟨h,hp,mass⟩ := rational_small_global a l dpos
    obtain ⟨P,_,pay,_,tail⟩ := prefix_density a hp.le (by simp [before,l]) dpos
    refine ⟨P,h,hp,n,?_⟩
    have w := (trialInterval_spec b P hp.le n).2.2
    change ((trialInterval b P h hp.le n).width:ℝ) ≤ 2*P.price a h + 3*minusOne (P.read h) + 16*(precision n:ℝ) at w
    have result : ((trialInterval b P h hp.le n).width:ℝ) < ε := by
      linarith only [w,(abs_lt.mp tail).2,mass,pay,pp,deq,dpos]
    exact_mod_cast result
  | some m =>
    obtain ⟨h,hp,hlt,small⟩ := rational_small_breakdown a l dpos
    obtain ⟨P,_,pay,wt,_⟩ := prefix_density a hp.le (by simpa [before,l] using hlt) dpos
    refine ⟨P,h,hp,n,?_⟩
    have w := (trialInterval_spec b P hp.le n).2.1
    change ((trialInterval b P h hp.le n).width:ℝ) ≤ P.multiplier h + P.price a h + 7*(precision n:ℝ) at w
    have result : ((trialInterval b P h hp.le n).width:ℝ) < ε := by
      linarith only [w,(abs_lt.mp wt).2,small,pay,pp,deq,dpos]
    exact_mod_cast result

abbrev SearchQuery := TrialCode × ℚ × ℕ

private def positiveClock (h : ℚ) := if 0 < h then h else 1

private theorem positiveClock_pos (h : ℚ) : 0 < positiveClock h := by
  unfold positiveClock
  split <;> positivity

/-- Each integer is a finite query. Unused codes refine the zero reference at horizon one.
Every rational table, positive horizon and evaluation precision occurs. -/
def searchInterval (b : Table) (i : ℕ) : Box :=
  let q := (Encodable.decode (α := SearchQuery) i).getD ([],1,i)
  trialInterval b q.1.decode (positiveClock q.2.1) (positiveClock_pos q.2.1).le q.2.2

theorem searchInterval_holds (b : Table) (i : ℕ) :
    (searchInterval b i).Holds (observable (b.state 0)) := by
  let q := (Encodable.decode (α := SearchQuery) i).getD ([],1,i)
  exact (trialInterval_spec b q.1.decode (positiveClock_pos q.2.1).le q.2.2).1

theorem search_has_witness (b : Table) {ε : ℚ} (he : 0 < ε) :
    ∃ i, (searchInterval b i).width < ε := by
  obtain ⟨P,h,hp,n,ready⟩ := short_trial b he
  obtain ⟨c,hc⟩ := TrialCode.decode_surjective P
  let q : SearchQuery := (c,h,n)
  refine ⟨Encodable.encode q,?_⟩
  simpa only [searchInterval,Encodable.encodek,Option.getD_some,q,positiveClock,if_pos hp,hc] using ready

/-- Least accepted code in the rational search. Its termination proof is erased
when the search executes; each test only compares the computed rational width. -/
def firstTrial (b : Table) (ε : ℚ) (he : 0 < ε) : ℕ :=
  Nat.find (search_has_witness b he)

theorem firstTrial_spec (b : Table) (ε : ℚ) (he : 0 < ε) :
    (searchInterval b (firstTrial b ε he)).width < ε ∧
    ∀ j < firstTrial b ε he, ε ≤ (searchInterval b j).width :=
  ⟨Nat.find_spec (search_has_witness b he),fun _ hj => le_of_not_gt (Nat.find_min (search_has_witness b he) hj)⟩

def Approximation.Table.enclose (b : Table) (ε : ℚ) (he : 0 < ε) : Box := searchInterval b (firstTrial b ε he)

theorem Approximation.Table.enclose_spec (b : Table) (ε : ℚ) (he : 0 < ε) :
    (b.enclose ε he).Holds (observable (b.state 0)) ∧ (b.enclose ε he).width < ε :=
  ⟨searchInterval_holds b (firstTrial b ε he),(firstTrial_spec b ε he).1⟩

private def sampleIndex (ε : ℚ) (he : 0 < ε) := Nat.find (exists_precision (show 0 < ε/12 by positivity))

/-- A name pays the Lipschitz cost of its selected rational Fourier sample on
both sides of that sample's enclosure. -/
@[macro_inline] def Name.enclose {a : State} (name : Name a) (ε : ℚ) (he : 0 < ε) : Box :=
  let n := sampleIndex ε he
  let b := (name.sample n).enclose (ε/2) (half_pos he)
  ⟨max 0 (b.lo-3*precision n),min 1 (b.hi+3*precision n)⟩

theorem Name.enclose_range {a : State} (name : Name a) (ε : ℚ) (he : 0 < ε) :
    0 ≤ (name.enclose ε he).lo ∧ (name.enclose ε he).hi ≤ 1 :=
  ⟨le_max_left _ _,min_le_left _ _⟩

theorem Name.enclose_spec {a : State} (name : Name a) (ε : ℚ) (he : 0 < ε) :
    (name.enclose ε he).Holds (observable a) ∧ (name.enclose ε he).width < ε := by
  let n := sampleIndex ε he
  let b := (name.sample n).enclose (ε/2) (half_pos he)
  have spec := (name.sample n).enclose_spec (ε/2) (half_pos he)
  change b.Holds (observable ((name.sample n).state 0)) ∧ b.width < ε/2 at spec
  have prec : precision n < ε/12 := Nat.find_spec (exists_precision (show 0 < ε/12 by positivity))
  have bound := (abs_le.mp (observable_lipschitz a ((name.sample n).state 0)))
  have err := name.error n
  have cast : (precision n:ℝ) = 1/((n:ℝ)+1) := by simp [precision]
  rw [← cast] at err
  change -(3*minusOne (a.val-(name.sample n).read 0)) ≤ _ ∧ _ ≤ 3*minusOne (a.val-(name.sample n).read 0) at bound
  refine ⟨?_,?_⟩
  · change ((max 0 (b.lo-3*precision n):ℚ):ℝ) ≤ observable a ∧
      observable a ≤ ((min 1 (b.hi+3*precision n):ℚ):ℝ)
    push_cast
    refine ⟨max_le (G_nonneg _) ?_,le_min (G_le_one _) ?_⟩ <;>
      linarith only [bound.1,bound.2,spec.1.1,spec.1.2,err]
  · change min 1 (b.hi+3*precision n)-max 0 (b.lo-3*precision n) < ε
    apply lt_of_le_of_lt (sub_le_sub (min_le_right _ _) (le_max_right _ _))
    have w := spec.2
    unfold Box.width at w
    linarith

end
end Toromi.Lifetime
