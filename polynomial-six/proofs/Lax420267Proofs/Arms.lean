import Lax420267Proofs.Stages

/-! Clean walks, the first deletion and the two possible four-vertex arms. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Set Lax420267 Lax420267.Graphs Lax420267Proofs.Geometry Lax420267Proofs.Separators
  Lax420267Proofs.Transversal Lax420267Proofs.Structural
namespace Lax420267Proofs.PolynomialSix
variable {V : Type} [Finite V] {G : SimpleGraph V} {A U S C K L W P X Y : Set V}
  {x y : V} {k Δ t a l u : ℕ} {v : ℕ → V}


variable {p q : V → Set V} {g : V → ℕ}

def Site (g : V → ℕ) (a M : ℕ) (T : Set V) : Prop :=
  (∀ y ∈ T, g y ≤ 2*a) ∨ (T.ncard ≤ M ∧ ∀ y ∈ T, 0 < g y)

/-- The last two implications are the interface used by the parent call. -/
def Counts (W : Set V) (g : V → ℕ) (a : ℕ) (v : ℕ → V) (l u : ℕ) : Prop :=
  u ≤ l+6 ∧ (Inside W v l u → u ≤ l+2) ∧
   (Inside W v l u → (∀ i, l ≤ i → i ≤ u → a < g (v i)) → u ≤ l)

structure Pack (G : SimpleGraph V) (A W : Set V) (p : V → Set V) (g : V → ℕ)
    (a t Δ : ℕ) : Prop where
  parts : Parts G A p (large t Δ)
  site : ∀ x ∈ A, Site g a (small t Δ) (p x)
  count : ∀ v l u, Short G p v l u → Inside A v l u → Counts W g a v l u

lemma changeShort (s : Short G p v l u) (va : Inside A v l u)
    (eq : ∀ x ∈ A, p x = q x) : Short G q v l u := by
  refine ⟨s.st,?_,s.len⟩
  intro i j h e b z
  exact s.cl _ _ h e b ((eq _ (va i h (by omega))).trans (z.trans (eq _ (va j (by omega) b)).symm))

lemma twoRuns (s : Short G p v l u) (va : Inside A v l u) (one : Single Y v l u)
    (xs : Separated G (A \ Y) X) (xe : ∀ x y, Link G X x y → p x = p y)
    (cover : Inside (Y ∪ X) v l u) : u ≤ l+2 := by
  have b := splitCount (k := 1) one (by
    intro i j il ju no
    have vi : Inside (A \ Y) v i j := fun z c d => ⟨va _ (by omega) (by omega),no z c d⟩
    exact singleCount ((s.sub il ju).one vi xs xe)
      (fun z c d => (cover z (by omega) (by omega)).resolve_left (no z c d)))
  omega

/-- At least one arm of a path with seven edges contains four more vertices. -/
lemma fourSide {j : ℕ} (a : l ≤ j) (b : j ≤ u) (bad : l+6 < u) :
    ∃ i m, l ≤ i ∧ m ≤ u ∧ m = i+3 ∧ ∀ z, i ≤ z → z ≤ m →
      z ≤ j+4 ∧ j ≤ z+4 ∧ z ≠ j := by
  by_cases h : j+4 ≤ u
  · exact ⟨j+1,j+4,by omega,by omega,by omega,fun z c d => by omega⟩
  exact ⟨j-4,j-1,by omega,by omega,by omega,fun z c d => by omega⟩

lemma avoidOther (one : Single Y v l u) {j : ℕ} (a : l ≤ j) (b : j ≤ u) (h : v j ∈ Y)
    {z : ℕ} (c : l ≤ z) (d : z ≤ u) (n : z ≠ j) : v z ∉ Y := by
  intro zY
  rcases Nat.lt_or_gt_of_ne n with e|e
  · exact one z j c e b zY h
  exact one j z a e d h zY

lemma countRound (r : Round G A W g a t Δ Y X)
    (ye : ∀ x y, Link G Y x y → p x = p y)
    (xe : ∀ x y, Link G X x y → p x = p y)
    (next : ∀ i j, l ≤ i → j ≤ u → Inside (A \ (Y ∪ X)) v i j →
       Counts (nb G A (Y ∪ X) 4) g a v i j)
    (s : Short G p v l u) (va : Inside A v l u) : Counts W g a v l u := by
  have one := s.one va r.sy ye
  refine ⟨?_,fun h => twoRuns s va one r.sx xe (fun z c d => r.cover (h z c d)),?_⟩
  · by_contra! bad
    by_cases hit : ∃ j, l ≤ j ∧ j ≤ u ∧ v j ∈ Y
    · obtain ⟨j,aj,bj,yj⟩ := hit
      obtain ⟨i,m,il,mu,eq,arm⟩ := fourSide aj bj bad
      have vi : Inside (A \ Y) v i m := fun z c d => ⟨va z (by omega) (by omega),
        avoidOther one aj bj yj (by omega) (by omega) (arm z c d).2.2⟩
      have solo := (s.sub il mu).one vi r.sx xe
      have bound := splitCount (k := 1) solo (by
        intro w z iw zm no
        have rest : Inside (A \ (Y ∪ X)) v w z := by
          intro h hw hz
          have hh := vi h (by omega) (by omega)
          exact ⟨hh.1,fun e => e.elim hh.2 (no h hw hz)⟩
        have n := next w z (by omega) (by omega) rest
        have atW : Inside (nb G A (Y ∪ X) 4) v w z := by
          intro h hw hz
          obtain ⟨f,b,_⟩ := arm h (by omega) (by omega)
          exact along s.st va aj bj (by omega) (by omega) (.inl yj) f b
        have out : ∀ h, w ≤ h → h ≤ z → a < g (v h) := by
          intro h hw hz
          obtain ⟨f,b,_⟩ := arm h (by omega) (by omega)
          exact lt_of_not_ge fun low => (rest h hw hz).2
            (r.inner _ (along s.st va aj bj (by omega) (by omega) yj f b) low)
        have := n.2.2 atW out
        omega)
      omega
    have vy : Inside (A \ Y) v l u :=
      fun z c d => ⟨va z c d,fun h => hit ⟨z,c,d,h⟩⟩
    have solo := s.one vy r.sx xe
    by_cases hitX : ∃ j, l ≤ j ∧ j ≤ u ∧ v j ∈ X
    · obtain ⟨j,aj,bj,xj⟩ := hitX
      obtain ⟨i,m,il,mu,eq,arm⟩ := fourSide aj bj bad
      have vi : Inside (A \ (Y ∪ X)) v i m := by
        intro z c d
        have yy := vy z (by omega) (by omega)
        exact ⟨yy.1,fun h => h.elim yy.2 (avoidOther solo aj bj xj
          (by omega) (by omega) (arm z c d).2.2)⟩
      have atW : Inside (nb G A (Y ∪ X) 4) v i m := by
        intro z c d
        obtain ⟨f,b,_⟩ := arm z c d
        exact along s.st va aj bj (by omega) (by omega) (.inr xj) f b
      have := (next i m il mu vi).2.1 atW
      omega
    have := (next l u le_rfl le_rfl (fun z c d =>
      ⟨va z c d,fun h => h.elim (vy z c d).2 (fun x => hitX ⟨z,c,d,x⟩)⟩)).1
    omega
  · intro h m
    have := singleCount one (fun z c d => r.outer _ (h z c d) (m z c d))
    omega
end Lax420267Proofs.PolynomialSix
