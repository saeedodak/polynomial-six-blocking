import Lax278242.Lower
import Lax278242Proofs.Basic
import Mathlib.Tactic.Linarith

open Lax278242.Lower Lax278242.Graphs Set
namespace Lax278242Proofs
variable {n : ℕ}

def up (x : Fin n) : Fin n := ⟨(x.val-1)/2,by omega⟩

theorem upEdge (x : Fin n) (h : 0 < x.val) : (binary n).Adj x (up x) := by
  right
  change x.val = 2*((x.val-1)/2)+1 ∨ x.val = 2*((x.val-1)/2)+2
  omega

theorem binaryTree (pos : 0 < n) : (binary n).IsTree := by
  let r : Fin n := ⟨0,pos⟩
  let inst : Nonempty (Fin n) := ⟨r⟩
  have go : ∀ x : Fin n, (binary n).Reachable x r := by
    intro x
    induction h : x.val using Nat.strong_induction_on generalizing x with
    | h k ih =>
      by_cases z : x.val = 0
      · have : x = r := Fin.ext z
        rw [this]
      have d : (up x).val < k := by unfold up; dsimp; omega
      exact (upEdge x (by omega)).reachable.trans (ih _ d _ rfl)
  have con : (binary n).Connected := SimpleGraph.Connected.mk fun x y => (go x).trans (go y).symm
  let f := fun x : Fin n => s(x,up x)
  have sub : (binary n).edgeSet ⊆ f '' (univ \ {r}) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      have ex : ∀ i j : Fin n, Child i.val j.val → s(i,j) ∈ f '' (univ \ {r}) := by
        intro i j c
        unfold Child at c
        have u : up j = i := Fin.ext (by change (j.val-1)/2 = i.val; omega)
        have ne : j ≠ r := fun eq => by rw [eq] at c; unfold r at c; dsimp at c; omega
        exact ⟨j,⟨trivial,ne⟩,by unfold f; rw [u,Sym2.eq_iff]; exact .inr ⟨rfl,rfl⟩⟩
      rcases ((binary n).mem_edgeSet.mp h) with c|c
      · exact ex x y c
      · rw [Sym2.eq_swap]; exact ex y x c
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨con,le_antisymm ?_ con.card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_coe_set_eq]
  have z := (ncard_mono sub).trans (ncard_image_le)
  have h := ncard_sdiff_add_ncard_of_subset (show ({r} : Set (Fin n)) ⊆ univ from subset_univ _)
  rw [ncard_singleton,ncard_univ] at h
  omega

theorem binaryDegree (n : ℕ) : DegreeAtMost (binary n) 3 := by
  intro x
  let t : Set ℕ := {(x.val-1)/2,2*x.val+1,2*x.val+2}
  have sz : t.ncard ≤ 3 := by
    apply le_trans (ncard_insert_le _ _)
    rw [ncard_pair (by omega : 2*x.val+1 ≠ 2*x.val+2)]
  apply le_trans _ sz
  apply ncard_le_ncard_of_injOn Fin.val _ (fun _ _ _ _ e => Fin.ext e)
  intro y h
  change Child x.val y.val ∨ Child y.val x.val at h
  unfold Child at h
  simp only [t,mem_insert_iff,mem_singleton_iff]
  omega

inductive Below (a : ℕ) : ℕ → Prop
  | start : Below a a
  | step {i j : ℕ} : Below a i → Child i j → Below a j

theorem belowLe {i j : ℕ} (h : Below i j) : i ≤ j := by
  induction h with
  | start => exact le_rfl
  | step _ c ih => unfold Child at c; omega

theorem siblingCut {A : Set (Fin n)} {x y z : Fin n}
    (l : y.val = 2*x.val+1) (r : z.val = 2*x.val+2)
    (link : Link (binary n) A y z) : x ∈ A := by
  by_contra hn
  have b : Below y.val z.val := by
    apply link.2.2 (fun t => Below y.val t.val) .start
    intro i _ j hj adj bi
    rcases adj with c|c
    · exact .step bi c
    generalize hg : i.val = t at bi c
    cases bi with
    | start => exact False.elim (hn (by rw [← show j = x from Fin.ext (by unfold Child at c; omega)]; exact hj))
    | @step a _ ba e =>
      have : j.val = a := by unfold Child at c e; omega
      rw [this]; exact ba
  have other : ∀ t, Below y.val t → t = y.val ∨ 2*y.val+1 ≤ t := by
    intro t h
    cases h with
    | start => exact .inl rfl
    | step a c => have := belowLe a; unfold Child at c; omega
  have := other _ b
  omega

theorem sameChild {p : Fin n → Set (Fin n)} {m : ℕ} (pp : Parts (binary n) univ p m)
    (bl : Blocking (binary n) univ p 1) (x : Fin n) (room : 2*x.val+2 < n) :
    ∃ y : Fin n, Child x.val y.val ∧ p x = p y := by
  let y : Fin n := ⟨2*x.val+1,by omega⟩
  let z : Fin n := ⟨2*x.val+2,room⟩
  by_cases a : p x = p y
  · exact ⟨y,.inl rfl,a⟩
  by_cases b : p x = p z
  · exact ⟨z,.inr rfl,b⟩
  have c : p y ≠ p z := by
    intro e
    have link := (pp y trivial).2.2.2.1 y (pp y trivial).1 z (by rw [e]; exact (pp z trivial).1)
    exact a ((pp y trivial).2.2.2.2 x (siblingCut (x := x) rfl rfl link))
  let v := fun i : ℕ => if i = 0 then y else if i = 1 then x else z
  have st : Steps (binary n) v 0 2 := by
    intro i _ h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
  have cl : Clean p v 0 2 := by
    intro i j h e f
    rcases (show i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Ne.symm a
    · exact c
    · exact b
  have := bl v 0 2 st (fun _ _ _ => trivial) cl
  omega

/--
---
conclusion: Lax278242.Lower.obstruction
---
If neither child shares the parent's part, connectivity separates the
two children and gives a clean path of length two. Following children
in the same part therefore yields a part of size at least $m+1$.
-/
theorem obstruction (m : ℕ) :
    let T := binary (2^(m+1)-1)
    T.IsTree ∧ DegreeAtMost T 3 ∧ ¬HasBlocking T 1 m := by
  let N := 2^(m+1)-1
  have np : 0 < N := by unfold N; have := Nat.lt_two_pow_self (n := m+1); omega
  refine ⟨binaryTree np,binaryDegree _,?_⟩
  rintro ⟨p,pp,bl⟩
  let root : Fin N := ⟨0,np⟩
  have part : ∀ i ≤ m, ∃ x : Fin N, p root = p x ∧ x.val+2 ≤ 2^(i+1) ∧
      i+1 ≤ {y | y ∈ p root ∧ y.val ≤ x.val}.ncard := by
    intro i hi
    induction i with
    | zero =>
      exact ⟨root,rfl,by change 0+2 ≤ 2^(0+1); decide,
        (ncard_pos).mpr ⟨root,(pp _ trivial).1,le_rfl⟩⟩
    | succ i ih =>
      obtain ⟨x,a,b,c⟩ := ih (by omega)
      have bound := Nat.pow_le_pow_right (show (0:ℕ) < 2 by decide)
        (show i+1+1 ≤ m+1 by omega)
      rw [pow_succ _ (i+1)] at bound
      obtain ⟨z,d,e⟩ := sameChild pp bl x (by omega)
      unfold Child at d
      have r : p root = p z := a.trans e
      refine ⟨z,r,by rw [pow_succ]; omega,?_⟩
      have sub : {y | y ∈ p root ∧ y.val ≤ x.val} ⊂ {y | y ∈ p root ∧ y.val ≤ z.val} := by
        refine ⟨fun _ h => ⟨h.1,h.2.trans (by omega)⟩,?_⟩
        intro sb
        have := (sb (show z ∈ {y | y ∈ p root ∧ y.val ≤ z.val} from
          ⟨by rw [r]; exact (pp _ trivial).1,le_rfl⟩)).2
        omega
      exact Nat.succ_le_of_lt (c.trans_lt (ncard_lt_ncard sub))
  obtain ⟨x,_,_,h⟩ := part m le_rfl
  have sub : {y | y ∈ p root ∧ y.val ≤ x.val} ⊆ p root := fun _ h => h.1
  have := h.trans ((ncard_mono sub).trans (pp root trivial).2.2.1)
  omega

end Lax278242Proofs
