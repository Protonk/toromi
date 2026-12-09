import Mathlib.Data.List.Basic

namespace Toromi.Records

inductive Verdict (A : Type) where
  | unattained | value (a : A) | ambiguous
  deriving DecidableEq, Repr

variable {S R Q A : Type}

def answers [DecidableEq R] (legal : List S) (obs : S → R) (ask : S → Q → A) (r : R) (q : Q) :=
  (legal.filter fun s => decide (obs s = r)).map fun s => ask s q

def classify [DecidableEq A] : List A → Verdict A
  | [] => .unattained
  | a :: rest => if rest.all (fun b => decide (b = a)) then .value a else .ambiguous

def lookup [DecidableEq R] [DecidableEq A] (legal : List S) (obs : S → R) (ask : S → Q → A)
    (r : R) (q : Q) := classify (answers legal obs ask r q)

theorem attained_iff [DecidableEq A] (xs : List A) (a : A) :
    classify xs = .value a ↔ a ∈ xs ∧ ∀ b ∈ xs, b = a := by
  cases xs with
  | nil => simp [classify]
  | cons x xs =>
    simp only [classify, List.all_eq_true, decide_eq_true_eq, List.mem_cons]
    split
    · rename_i h
      constructor
      · intro e
        obtain rfl := Verdict.value.inj e
        exact ⟨Or.inl rfl, fun b hb => hb.elim id (h b)⟩
      · rintro ⟨_, h⟩
        exact congrArg Verdict.value (h x (.inl rfl))
    · rename_i disagree
      constructor
      · intro h
        contradiction
      · rintro ⟨_, h⟩
        exact False.elim (disagree (fun b hb => (h b (.inr hb)).trans (h x (.inl rfl)).symm))

theorem lookup_iff [DecidableEq R] [DecidableEq A] (legal : List S) (obs : S → R)
    (ask : S → Q → A) (r : R) (q : Q) (a : A) :
    lookup legal obs ask r q = .value a ↔
      (∃ s ∈ legal, obs s = r) ∧ ∀ s ∈ legal, obs s = r → ask s q = a := by
  rw [lookup, attained_iff]
  simp only [answers, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨s, ⟨hs, hr⟩, _⟩, h⟩
    exact ⟨⟨s, hs, hr⟩, fun t ht he => h _ ⟨t, ⟨ht, he⟩, rfl⟩⟩
  · rintro ⟨⟨s, hs, hr⟩, h⟩
    refine ⟨⟨s, ⟨hs, hr⟩, h s hs hr⟩, ?_⟩
    rintro _ ⟨t, ⟨ht, he⟩, rfl⟩
    exact h t ht he

theorem unattained_iff [DecidableEq R] [DecidableEq A] (legal : List S) (obs : S → R)
    (ask : S → Q → A) (r : R) (q : Q) :
    lookup legal obs ask r q = .unattained ↔ ∀ s ∈ legal, obs s ≠ r := by
  have aux (xs : List A) : classify xs = .unattained ↔ xs = [] := by
    cases xs with
    | nil => simp [classify]
    | cons a xs => simp only [classify]; split <;> simp
  simp [lookup, aux, answers, List.filter_eq_nil_iff]

theorem decoder_iff_same_answers [DecidableEq R] [DecidableEq A] (legal : List S)
    (obs : S → R) (ask : S → Q → A) :
    (∃ read : R → Q → Verdict A, ∀ s ∈ legal, ∀ q, read (obs s) q = .value (ask s q)) ↔
    ∀ s ∈ legal, ∀ t ∈ legal, obs s = obs t → ∀ q, ask s q = ask t q := by
  constructor
  · rintro ⟨read, h⟩ s hs t ht eq q
    exact Verdict.value.inj ((h s hs q).symm.trans (eq ▸ h t ht q))
  · intro h
    refine ⟨lookup legal obs ask, fun s hs q => (lookup_iff ..).2 ⟨⟨s, hs, rfl⟩, ?_⟩⟩
    exact fun t ht e => h t ht s hs e q

structure Machine (S : Type) where
  legal : List S
  step : S → S
  closed : ∀ s ∈ legal, step s ∈ legal

/-- Choose 'retain' as the retained observation or as the identity on full states. -/
def updateTest [DecidableEq R] [DecidableEq A] (m : Machine S) (obs : S → R) (retain : S → A) :=
  m.legal.all fun s => decide (lookup m.legal obs (fun t (_ : Unit) => retain (m.step t))
      (obs s) () = .value (retain (m.step s)))

theorem update_iff [DecidableEq R] [DecidableEq A] (m : Machine S) (obs : S → R) (retain : S → A) :
    updateTest m obs retain = true ↔
    ∀ s ∈ m.legal, ∀ t ∈ m.legal, obs s = obs t → retain (m.step s) = retain (m.step t) := by
  simp only [updateTest, List.all_eq_true, decide_eq_true_eq, lookup_iff]
  constructor
  · intro h s hs t ht e
    exact (h t ht).2 s hs e
  · intro h s hs
    exact ⟨⟨s, hs, rfl⟩, fun t ht e => h t ht s hs e⟩

end Toromi.Records
