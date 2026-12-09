import Mathlib.Data.Set.Image
import Mathlib.Algebra.Group.Defs

namespace Toromi.Continuation
universe u v w
variable {T : Type u} {X : Type v} {Y : Type w}

structure Flow (T X : Type*) [AddMonoid T] where
  run : T → X → X
  start : ∀ x, run 0 x = x
  append : ∀ s t x, run (s+t) x = run t (run s x)

def receive (R : X → Y) (x : X) : Set.range R := ⟨R x, x, rfl⟩

/-- An algebraic action. Continuity of a quotient action is an additional question. -/
theorem descent [AddMonoid T] (F : Flow T X) (R : X → Y) :
    (∃ G : Flow T (Set.range R), ∀ t x, G.run t (receive R x) = receive R (F.run t x)) ↔
    ∀ t x y, R x = R y → R (F.run t x) = R (F.run t y) := by
  constructor
  · rintro ⟨G,h⟩ t x y e
    have eq : receive R x = receive R y := Subtype.ext e
    exact congrArg Subtype.val ((h t x).symm.trans ((congrArg (G.run t) eq).trans (h t y)))
  · intro h
    let rep (r : Set.range R) := Classical.choose r.property
    have section_eq (r : Set.range R) : R (rep r) = r := Classical.choose_spec r.property
    let step t (r : Set.range R) := receive R (F.run t (rep r))
    have intertwine t x : step t (receive R x) = receive R (F.run t x) :=
      Subtype.ext (h t _ _ (section_eq _))
    refine ⟨⟨step, ?_, ?_⟩, intertwine⟩
    · intro r
      exact Subtype.ext ((congrArg R (F.start _)).trans (section_eq r))
    · intro s t r
      exact (congrArg (receive R) (F.append s t (rep r))).trans (intertwine t _).symm

/-- Equality of mapped options preserves the entire domain, including failure times. -/
theorem partial_descent (F : T → X → Option X) (R : X → Y) :
    (∃ G : T → Set.range R → Option Y, ∀ t x, G t (receive R x) = (F t x).map R) ↔
    ∀ t x y, R x = R y → (F t x).map R = (F t y).map R := by
  constructor
  · rintro ⟨G,h⟩ t x y e
    exact (h t x).symm.trans ((congrArg (G t) (Subtype.ext e : receive R x = receive R y)).trans (h t y))
  · intro h
    exact ⟨fun t r => (F t (Classical.choose r.property)).map R,
      fun t x => h t _ _ (Classical.choose_spec (receive R x).property)⟩

/-- A partial evolution at every elapsed time. The certificate may cover a shorter interval. -/
structure Procedure (T X C : Type*) [Zero T] [LE T] [LT T]
    (path : T → X → Option X) (cert : C → X → Prop) where
  duration : C → T
  next : C → C
  positive : ∀ c, 0 < duration c
  realized : ∀ c, ∃ x, cert c x
  through : ∀ c x, cert c x → ∀ t, 0 ≤ t → t ≤ duration c → ∃ y, path t x = some y
  endpoint : ∀ c x, cert c x → ∃ y, path (duration c) x = some y ∧ cert (next c) y

theorem two_steps {C : Type*} [AddMonoid T] [LE T] [LT T] (path : T → X → Option X)
    (law : ∀ s t x, path (s+t) x = (path s x).bind (path t)) (cert : C → X → Prop)
    (P : Procedure T X C path cert) (c : C) (x : X) (h : cert c x) :
    ∃ z, path (P.duration c + P.duration (P.next c)) x = some z ∧ cert (P.next (P.next c)) z := by
  obtain ⟨y,hy,cy⟩ := P.endpoint c x h
  obtain ⟨z,hz,cz⟩ := P.endpoint _ y cy
  exact ⟨z, by rw [law,hy]; exact hz, cz⟩

theorem same_solution {A B : X → Prop} {e : Option X}
    (first : ∃ x, e = some x ∧ A x) (second : ∃ y, e = some y ∧ B y) :
    ∃ x, e = some x ∧ A x ∧ B x := by
  obtain ⟨x,hx,ax⟩ := first
  obtain ⟨y,hy,by'⟩ := second
  obtain rfl := Option.some.inj (hx.symm.trans hy)
  exact ⟨x,hx,ax,by'⟩
end Toromi.Continuation
