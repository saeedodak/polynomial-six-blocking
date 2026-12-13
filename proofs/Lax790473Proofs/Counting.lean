import Lax790473Proofs.Merge

open Lax790473.Graphs
namespace Lax790473Proofs
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Lax790473.Geometry
variable {S C : Set V} {d g : V → ℕ} {R w D : ℕ}

open Set

variable {p : V → Set V} {T : Set V} {k : ℕ}

def Single (T : Set V) (v : ℕ → V) (l u : ℕ) :=
  ∀ i j, l ≤ i → i < j → j ≤ u → v i ∈ T → v j ∈ T → False

/-- Deleting at most one distinguished vertex leaves at most two intervals. -/
theorem splitCount (s : Single T v l u)
    (tail : ∀ i j, l ≤ i → j ≤ u → Inside Tᶜ v i j → j+1 ≤ i+k) :
    u+1 ≤ l+(2*k+1) := by
  by_cases h : ∃ t, l ≤ t ∧ t ≤ u ∧ v t ∈ T
  · obtain ⟨t,a,b,c⟩ := h
    have left : t ≤ l+k := by
      by_cases ht : 0 < t
      · have := tail l (t-1) le_rfl (by omega)
          (fun i e f hi => s i t e (by omega) b hi c)
        omega
      · omega
    have := tail (t+1) u (by omega) le_rfl (fun i e f hi => s t i a e f c hi)
    omega
  · have := tail l u le_rfl le_rfl (fun i e f hi => h ⟨i,e,f,hi⟩)
    omega

theorem singleCount (s : Single T v l u) (va : Inside T v l u) : u+1 ≤ l+1 := by
  by_contra hn
  exact s l u le_rfl (by omega) le_rfl (va _ le_rfl (by omega)) (va _ (by omega) le_rfl)

structure Short (G : SimpleGraph V) (p : V → Set V) (v : ℕ → V) (l u : ℕ) : Prop where
  st : Steps G v l u
  cl : Clean p v l u
  len : u ≤ l+7

theorem Short.sub (s : Short G p v l u) {i j} (a : l ≤ i) (b : j ≤ u) : Short G p v i j :=
  ⟨subSteps s.st a b, subClean s.cl a b, by have := s.len; omega⟩

theorem Short.one (s : Short G p v l u) (va : Inside A v l u) (sep : Separated G A T)
    (same : ∀ x y, Link G T x y → p x = p y) : Single T v l u := by
  intro i j a b c e f
  have t := s.sub a c
  exact s.cl _ _ a b c (same _ _ (sep v i j b.le t.len t.st (subIn va a c) e f))

theorem widen {F F' : ℕ} (h : F ≤ F') {p : V → Set V}
    (pp : Parts G A p F) : Parts G A p F' := by
  intro x hx
  obtain ⟨a,b,c,e,f⟩ := pp x hx
  exact ⟨a,b,c.trans h,e,f⟩


end Lax790473Proofs
