import Lax790473Proofs.Balance

open Lax790473.Graphs
namespace Lax790473Proofs
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Set
variable {S C T : Set V} {k Δ b w D : ℕ} {d : V → ℕ}

open Lax790473.Separators
variable [Finite V] {U L R : Set V} {e : V → ℕ}

open Lax790473.Transversal

open Lax790473.Geometry
variable {f : V → ℕ} {r : ℕ}

theorem minorThin {M : ℕ} {q : V → Set V} (pp : Parts G A q M)
    (thin : Thin G A k) : Thin (contract G A q) (q '' A) k := by
  intro F fam
  have h : Family G A (expand A q '' F) := by
    constructor
    · rintro _ ⟨X,hx,rfl⟩
      exact ⟨fun _ a => a.1,expandConn pp (fam.1 X hx).1 (fam.1 X hx).2⟩
    · rintro _ ⟨X,hx,rfl⟩ _ ⟨Y,hy,rfl⟩
      obtain ⟨z,a,b⟩ := fam.2 X hx Y hy
      obtain ⟨x,xa,rfl⟩ := (fam.1 X hx).1 a
      exact ⟨x,⟨xa,a⟩,xa,b⟩
  obtain ⟨T,ta,small,hit⟩ := thin _ h
  refine ⟨q '' T,image_mono ta,(ncard_image_le).trans small,?_⟩
  intro X hx
  obtain ⟨x,a,b⟩ := hit _ (mem_image_of_mem _ hx)
  exact ⟨q x,a.2,mem_image_of_mem _ b⟩

/-- On each connected component the layer indices fit in an interval
of length t. The offset allows intervals that start below zero. -/
theorem stripThin (lf : Layered G f k) (s t : ℕ) (tag : V → ℕ)
    (constant : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → tag x = tag y)
    (fits : ∀ x ∈ A, tag x ≤ f x + s ∧ f x + s < tag x + t) : Thin G A (t*k) := by
  intro F fam
  by_cases ne : F.Nonempty
  · obtain ⟨X,hx⟩ := ne
    obtain ⟨x,ax,_⟩ := fam.2 X hx X hx
    have same : ∀ Y ∈ F, ∀ y ∈ Y, tag y = tag x := by
      intro Y hy y ay
      obtain ⟨z,zx,zy⟩ := fam.2 X hx Y hy
      have aux : ∀ W ∈ F, ∀ a ∈ W, ∀ b ∈ W, tag a = tag b := by
        intro W h a ha b hb
        obtain ⟨sub,con⟩ := fam.1 W h
        exact (con _ ha _ hb).2.2 (fun u => tag a = tag u) rfl
          (fun i hi j hj e eq => eq.trans (constant i (sub hi) j (sub hj) e))
      exact (aux _ hy y ay z zy).trans (aux _ hx z zx x ax)
    have ff : Family G univ F := ⟨fun i a => ⟨subset_univ _,(fam.1 i a).2⟩,fam.2⟩
    obtain ⟨T,small,hit⟩ := lf.2 _ ff
    let B := {y | y ∈ A ∧ y ∈ T ∧ tag y = tag x}
    refine ⟨B,fun _ h => h.1,?_,?_⟩
    · let P := fun i : Fin t => {y | y ∈ T ∧ f y = tag x + i.val - s}
      have ca : (univ : Set (Fin t)).ncard = t := by simp
      rw [← ca] -- use the finite interval as index set
      apply coverSize univ P (fun _ _ => small _)
      rintro y ⟨a,b,c⟩
      have := fits y a
      exact ⟨⟨f y+s-tag x,by omega⟩,trivial,b,by dsimp; omega⟩
    · intro Y hy
      obtain ⟨y,a,b⟩ := hit _ hy
      exact ⟨y,a,(fam.1 Y hy).1 a,b,same Y hy _ a⟩
  · refine ⟨∅,empty_subset _,by simp,fun X h => False.elim (ne ⟨X,h⟩)⟩

def gap (r m : ℕ) := min (m % (3*r)) (3*r - m % (3*r))
def center (r m : ℕ) := if m % (3*r) ≤ r then m - m % (3*r) else m + (3*r - m % (3*r))
def floorTag (r m : ℕ) := m - m % (3*r)

theorem advance (hr : 2 ≤ r) (m : ℕ) :
    (gap r (m+1) ≤ gap r m + 1 ∧ gap r m ≤ gap r (m+1) + 1) ∧
    (gap r m ≤ r → gap r (m+1) ≤ r → center r m = center r (m+1)) ∧
    (0 < gap r (m+1) → floorTag r m = floorTag r (m+1)) := by
  have hm := Nat.mod_lt m (show 0 < 3*r by omega)
  have := Nat.mod_le m (3*r)
  unfold gap center floorTag
  rw [← Nat.mod_add_mod m (3*r) 1]
  by_cases h : m % (3*r) + 1 < 3*r
  · rw [Nat.mod_eq_of_lt h]
    split_ifs <;> omega
  · rw [show m % (3*r) + 1 = 3*r by omega,Nat.mod_self]
    split_ifs <;> omega

omit [Finite V] in
theorem gapLayer (hr : 2 ≤ r) (lay : Layering G f) : Layering G (gap r ∘ f) := by
  intro x y e
  have := lay e; have := lay e.symm
  simp only [Function.comp_apply]
  rcases (show f x = f y ∨ f x = f y + 1 ∨ f y = f x + 1 by omega) with a|a|a
  · rw [a]; omega
  · rw [a]; exact (advance hr _).1.1
  · rw [a]; exact (advance hr _).1.2

theorem bandThin (hr : 2 ≤ r) (lf : Layered G f k) :
    Thin G (Band (gap r ∘ f) r) (k*(2*r+1)) := by
  rw [Nat.mul_comm]
  apply stripThin lf r _ (center r ∘ f)
  · intro x a y b e
    change gap r (f x) ≤ r at a
    change gap r (f y) ≤ r at b
    have := lf.1 e; have := lf.1 e.symm
    simp only [Function.comp_apply]
    rcases (show f x = f y ∨ f x = f y + 1 ∨ f y = f x + 1 by omega) with z|z|z
    · rw [z]
    · rw [z] at a ⊢; exact ((advance hr _).2.1 b a).symm
    · rw [z] at b ⊢; exact (advance hr _).2.1 a b
  · intro x a
    change gap r (f x) ≤ r at a
    have := Nat.mod_le (f x) (3*r)
    unfold gap at a
    simp only [Function.comp_apply, center]
    split <;> omega

theorem restThin (hr : 2 ≤ r) (lf : Layered G f k)
    (pos : ∀ x ∈ A, 0 < (gap r ∘ f) x) : Thin G A (3*k*r) := by
  rw [show 3*k*r = (3*r)*k by ring]
  apply stripThin lf 0 _ (floorTag r ∘ f)
  · intro x a y b e
    have ha := pos x a; have hb := pos y b
    have := lf.1 e; have := lf.1 e.symm
    simp only [Function.comp_apply] at ha hb ⊢
    rcases (show f x = f y ∨ f x = f y + 1 ∨ f y = f x + 1 by omega) with z|z|z
    · rw [z]
    · rw [z] at ha ⊢; exact ((advance hr _).2.2 ha).symm
    · rw [z] at hb ⊢; exact (advance hr _).2.2 hb
  · intro x _
    have := Nat.mod_lt (f x) (show 0 < 3*r by omega)
    simp only [Function.comp_apply,floorTag]
    omega

end Lax790473Proofs
