import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Lax420267

/-!
Structural lemmas from the earlier six-blocking proof. These supply the
separation, contraction, joining and transversal arguments used below.
-/

set_option autoImplicit false

namespace Lax420267Proofs.Geometry
open Lax420267.Graphs
variable {V : Type}

def Band (g : V → ℕ) (R : ℕ) := {x | g x ≤ R}


def Residual (G : SimpleGraph V) (g : V → ℕ) (M F : ℕ) : Prop :=
  ∀ Z : Set V, (∀ x ∈ Z, 0 < g x) → ∀ q : V → Set V, Parts G Z q M →
    ∃ p : V → Set V, Parts G Z p F ∧ Blocking G Z p 2 ∧
      ∀ x ∈ Z, ∀ y ∈ q x, p x = p y

/-- Ceiling of seven halves times the binary logarithm, for positive inputs. -/
def rise (m : ℕ) := (Nat.clog 2 (m^7) + 1)/2

end Lax420267Proofs.Geometry

/- Separators -/
section
/-!
## Balanced separations and detached levels

Assume that in each induced subgraph any sufficiently large set of marked
vertices admits a separation of order at most $k$ with at most two thirds
of the marks strictly on either side. For maximum degree at most $\Delta$,
a detached depth function exists. Within any connected set at depths at least
$b$, at most $90 k\Delta(15\Delta)^t$ vertices have depth at most $b+t$.
A vertex's neighbours one level up towards the root are connected inside
that level. These are the consequences of the detached tree-partition lemma
of Distel, Hickingbotham, Seweryn and Wood that we use.
-/

namespace Lax420267Proofs.Separators
open Lax420267.Graphs
variable {V : Type} (G : SimpleGraph V)

def Sides (A L R : Set V) : Prop :=
  L ∪ R = A ∧ ∀ x ∈ A, ∀ y ∈ A, G.Adj x y →
    (x ∈ L ∧ y ∈ L) ∨ (x ∈ R ∧ y ∈ R)

def Balanced (U : Set V) (k : ℕ) : Prop :=
  ∀ A ⊆ U, ∀ S ⊆ A, 15*k ≤ S.ncard →
    ∃ L R, Sides G A L R ∧ (L ∩ R).ncard ≤ k ∧
      3 * (S \ L).ncard ≤ 2 * S.ncard ∧ 3 * (S \ R).ncard ≤ 2 * S.ncard

def Levels (A : Set V) (d : V → ℕ) (w D : ℕ) : Prop :=
  (∀ ⦃x y⦄, x ∈ A → y ∈ A → G.Adj x y → d x ≤ d y + 1) ∧
  (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, G.Adj x y → G.Adj x z →
    d x = d y + 1 → d x = d z + 1 →
    Link G {v | v ∈ A ∧ d v = d y} y z) ∧
  ∀ C ⊆ A, ConnectedIn G C → ∀ b : ℕ, (∀ x ∈ C, b ≤ d x) →
    ∀ t : ℕ, {x | x ∈ C ∧ d x ≤ b+t}.ncard ≤ w * D^t

end Lax420267Proofs.Separators
end

/- Transversal -/
section
/-!
## Intersecting connected sets and balanced separations

If each pairwise intersecting family of nonempty connected vertex sets can
be hit by $k$ vertices, there are balanced separations of order at most $k$.
We also use a layered version where at most $k$ vertices are taken per layer.
-/

namespace Lax420267Proofs.Transversal
open Lax420267.Graphs Lax420267Proofs.Separators
variable {V : Type} (G : SimpleGraph V)

def Family (A : Set V) (F : Set (Set V)) : Prop :=
  (∀ X ∈ F, X ⊆ A ∧ ConnectedIn G X) ∧ ∀ X ∈ F, ∀ Y ∈ F, (X ∩ Y).Nonempty

def Thin (A : Set V) (k : ℕ) : Prop :=
  ∀ F, Family G A F → ∃ T : Set V, T ⊆ A ∧ T.ncard ≤ k ∧ ∀ X ∈ F, (X ∩ T).Nonempty

def Layered (f : V → ℕ) (k : ℕ) : Prop :=
  Layering G f ∧ ∀ F, Family G Set.univ F → ∃ T : Set V,
    (∀ i, {x | x ∈ T ∧ f x = i}.ncard ≤ k) ∧ ∀ X ∈ F, (X ∩ T).Nonempty

end Lax420267Proofs.Transversal
end

/- LogBounds -/
section
open Real
namespace Lax420267Proofs.Structural

theorem twoHigh : (1:ℝ) < 2 := by norm_num

theorem logCeil (m : ℕ) (hm : 0 < m) :
    logb 2 m ≤ (Nat.clog 2 m : ℝ) ∧ (Nat.clog 2 m : ℝ) ≤ logb 2 m + 1 := by
  have n : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have c := Real.natCeil_logb_natCast 2 m
  norm_num at c
  rw [← c]
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (logb_nonneg twoHigh n)).le⟩

theorem logLimit {x : ℝ} (p : 0 < x) (t : ℕ) (h : x ≤ 2^t) :
    logb 2 x ≤ t := by
  have := logb_le_logb_of_le twoHigh p h
  rwa [logb_pow,logb_self_eq_one twoHigh,mul_one] at this

theorem logStart {Δ : ℕ} (a : 4 ≤ Δ) : 2 ≤ logb 2 Δ ∧ 1 ≤ logb 2 (logb 2 Δ) := by
  have d : (2:ℝ)^2 ≤ Δ := by norm_num; exact_mod_cast a
  have x := logb_le_logb_of_le twoHigh (by norm_num) d
  rw [logb_pow,logb_self_eq_one twoHigh,mul_one] at x
  norm_num at x
  exact ⟨x,(logb_self_eq_one twoHigh).symm.le.trans (logb_le_logb_of_le twoHigh (by norm_num) x)⟩

end Lax420267Proofs.Structural
end

/- Basic -/
section
open Lax420267.Graphs
namespace Lax420267Proofs.Structural
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

theorem reflL (G : SimpleGraph V) (hx : x ∈ A) : Link G A x x :=
  ⟨hx, hx, fun _ h _ => h⟩

theorem symL (h : Link G A x y) : Link G A y x := by
  refine ⟨h.2.1, h.1, fun P py st => ?_⟩
  by_contra hn
  exact h.2.2 (fun z => ¬ P z) hn
    (fun a ha b hb e na pb => na (st b hb a ha e.symm pb)) py

theorem transL (h : Link G A x y) (g : Link G A y z) : Link G A x z :=
  ⟨h.1, g.2.1, fun P p st => g.2.2 P (h.2.2 P p st) st⟩

theorem edgeL (hx : x ∈ A) (hy : y ∈ A) (e : G.Adj x y) : Link G A x y :=
  ⟨hx, hy, fun _ p st => st x hx y hy e p⟩

theorem monoL (h : Link G A x y) (s : A ⊆ B) : Link G B x y :=
  ⟨s h.1, s h.2.1, fun P p st => h.2.2 P p
    (fun a ha b hb => st a (s ha) b (s hb))⟩

def comp (G : SimpleGraph V) (A : Set V) (x : V) := {y | Link G A x y}

theorem eqComp (h : Link G A x y) : comp G A x = comp G A y :=
  Set.ext fun _ => ⟨transL (symL h), transL h⟩

theorem compSub (G : SimpleGraph V) (A : Set V) (x : V) : comp G A x ⊆ A :=
  fun _ h => h.2.1

theorem connComp (G : SimpleGraph V) (A : Set V) (x : V) : ConnectedIn G (comp G A x) := by
  intro a ha b hb
  have aux : ∀ t, Link G A x t → Link G (comp G A x) x t := by
    intro t ht
    have hh : x ∈ comp G A x := reflL G ht.1
    refine (ht.2.2 (fun i => Link G (comp G A x) x i) (reflL G hh) ?_)
    intro i hi j hj e h
    exact transL h (edgeL h.2.1 (transL (show Link G A x i from h.2.1) (edgeL hi hj e)) e)
  exact transL (symL (aux a ha)) (aux b hb)

theorem subSteps (st : Steps G v l u) {i j} (a : l ≤ i) (b : j ≤ u) : Steps G v i j :=
  fun t h k => st t (by omega) (by omega)

theorem subIn (h : Inside A v l u) {i j} (a : l ≤ i) (b : j ≤ u) : Inside A v i j :=
  fun t e f => h t (by omega) (by omega)

theorem subClean {p : V → Set V} (h : Clean p v l u) {i j} (a : l ≤ i) (b : j ≤ u) :
    Clean p v i j := fun s t e f g => h s t (by omega) f (by omega)

theorem walkL (st : Steps G v l u) (va : Inside A v l u) (lu : l ≤ u) :
    Link G A (v l) (v u) := by
  induction u, lu using Nat.le_induction with
  | base => exact reflL G (va _ le_rfl le_rfl)
  | succ i hi ih =>
    exact transL (ih (subSteps st le_rfl (by omega)) (subIn va le_rfl (by omega)))
      (edgeL (va _ hi (by omega)) (va _ (by omega) le_rfl) (st _ hi (by omega)))

def Slow (G : SimpleGraph V) (A : Set V) (f : V → ℕ) :=
  ∀ ⦃x y⦄, x ∈ A → y ∈ A → G.Adj x y → f x ≤ f y + 1

theorem slope {f : V → ℕ} (hf : Slow G A f) (st : Steps G v l u)
    (va : Inside A v l u) (lu : l ≤ u) :
    f (v u) + l ≤ f (v l) + u ∧ f (v l) + l ≤ f (v u) + u := by
  induction u, lu using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ i hi ih =>
    obtain ⟨a,b⟩ := ih (subSteps st le_rfl (by omega)) (subIn va le_rfl (by omega))
    have c := hf (va _ hi (by omega)) (va _ (by omega) le_rfl) (st _ hi (by omega))
    have d := hf (va _ (by omega) le_rfl) (va _ hi (by omega)) (st _ hi (by omega)).symm
    omega

theorem nearby {f : V → ℕ} (hf : Slow G A f) (st : Steps G v l u)
    (va : Inside A v l u) (hu : u ≤ l+7) {i j}
    (hi : l ≤ i) (hi' : i ≤ u) (hj : l ≤ j) (hj' : j ≤ u) :
    f (v i) ≤ f (v j) + 7 := by
  rcases Nat.le_total i j with ij|ji
  · have := slope hf (subSteps st hi hj') (subIn va hi hj') ij
    omega
  · have := slope hf (subSteps st hj hi') (subIn va hj hi') ji
    omega

end Lax420267Proofs.Structural
end

/- Detach -/
section
open Lax420267.Graphs
namespace Lax420267Proofs.Structural
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Set
variable {S C T : Set V} {k Δ b w D : ℕ} {d : V → ℕ}

def Detached (G : SimpleGraph V) (A B : Set V) :=
  ∀ x ∈ A, x ∉ B → ∀ y ∈ B, ∀ z ∈ B, G.Adj x y → G.Adj x z → Link G B y z

variable [Finite V]
theorem detach (G : SimpleGraph V) (sub : S ⊆ A) :
    ∃ B, S ⊆ B ∧ B ⊆ A ∧ B.ncard ≤ 2*S.ncard ∧ Detached G A B := by
  classical
  let ok := fun B : Set V => S ⊆ B ∧ B ⊆ A ∧ ∃ T : Set V, B.ncard+T.ncard ≤ 2*S.ncard ∧
    ∀ x ∈ B, ∃ t ∈ T, Link G B x t
  have ex : ∃ n, ∃ B, ok B ∧ Bᶜ.ncard = n := by
    refine ⟨_,S,⟨Subset.rfl,sub,S,by omega,?_⟩,rfl⟩
    exact fun x h => ⟨x,h,reflL G h⟩
  obtain ⟨B,⟨sb,ba,T,ct,rep⟩,sz⟩ := Nat.find_spec ex
  refine ⟨B,sb,ba,by omega,?_⟩
  intro x xa xb y yb z zb xy xz
  by_contra hn
  obtain ⟨r,rt,yr⟩ := rep _ yb
  obtain ⟨s,st,zs⟩ := rep _ zb
  have rs : s ≠ r := fun e => hn (transL yr (symL (e ▸ zs : Link G B z r)))
  let C := insert x B
  have bc : B ⊆ C := subset_insert _ _
  have xc : x ∈ C := mem_insert _ _
  have xs : Link G C x s := transL (edgeL xc (bc zb) xz) (monoL zs bc)
  have xr : Link G C x r := transL (edgeL xc (bc yb) xy) (monoL yr bc)
  have hc : ok C := by
    refine ⟨sb.trans bc,insert_subset xa ba,T \ {r},?_,?_⟩
    · have a : C.ncard = B.ncard + 1 := ncard_insert_of_notMem xb
      have q := ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr rt)
      rw [ncard_singleton] at q
      omega
    · rintro i (hi|hi)
      · subst i; exact ⟨s,⟨st,rs⟩,xs⟩
      obtain ⟨t,tt,it⟩ := rep _ hi
      by_cases e : t = r
      · subst t
        exact ⟨s,⟨st,rs⟩,transL (monoL it bc) (transL (symL xr) xs)⟩
      exact ⟨t,⟨tt,e⟩,monoL it bc⟩
  have hs : Cᶜ ⊂ Bᶜ := ⟨fun _ h k => h (bc k),fun k => k xb xc⟩
  have := Nat.find_min' ex ⟨_,hc,rfl⟩
  have := ncard_lt_ncard hs
  omega

theorem coverSize {I : Type} [Finite I] (index : Set I) (pieces : I → Set V)
    (bd : ∀ i ∈ index, (pieces i).ncard ≤ k)
    (sub : ∀ x ∈ A, ∃ i ∈ index, x ∈ pieces i) :
    A.ncard ≤ index.ncard * k := by
  classical
  induction index, Set.toFinite index using Set.Finite.induction_on generalizing A with
  | empty =>
    have : A = ∅ := eq_empty_of_forall_notMem fun x h => by
      obtain ⟨i,a,_⟩ := sub _ h
      exact a
    simp [this]
  | @insert i J h _ ih =>
    have sm : (A \ pieces i).ncard ≤ J.ncard * k := by
      apply ih (fun j hj => bd j (mem_insert_of_mem _ hj))
      intro x hx
      obtain ⟨j,hj,hxj⟩ := sub x hx.1
      rcases hj with rfl|hj
      · exact False.elim (hx.2 hxj)
      · exact ⟨j,hj,hxj⟩
    have sb : A ⊆ (A \ pieces i) ∪ pieces i :=
      fun x a => or_iff_not_imp_right.mpr fun h => ⟨a,h⟩
    have := (ncard_mono sb).trans (ncard_union_le _ _)
    have := bd i (mem_insert _ _)
    rw [ncard_insert_of_notMem h,Nat.add_mul,one_mul]
    omega

def frontier (G : SimpleGraph V) (A B : Set V) :=
  {x | x ∈ A \ B ∧ ∃ y ∈ B, G.Adj x y}

theorem frontierSize (deg : DegreeAtMost G Δ) : (frontier G A B).ncard ≤ B.ncard * Δ := by
  apply coverSize B (fun y => {x | G.Adj y x}) (fun i _ => deg i)
  rintro x ⟨_,y,hy,e⟩
  exact ⟨y,hy,e.symm⟩

end Lax420267Proofs.Structural
end

/- Forest -/
section
open Lax420267.Graphs
namespace Lax420267Proofs.Structural
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Set
variable {S C T : Set V} {k Δ b w D : ℕ} {d : V → ℕ}

open Lax420267Proofs.Separators
variable [Finite V] {U L R : Set V} {e : V → ℕ}

def first (A : Set V) (d : V → ℕ) (n : ℕ) := {x | x ∈ A ∧ d x ≤ n}

structure Root (G : SimpleGraph V) (A S : Set V) (d : V → ℕ) (k Δ : ℕ) : Prop where
  levels : Levels G A d (90*k*Δ) (15*Δ)
  start : ∀ x ∈ S, d x = 0
  small : (first A d 0).ncard + 5*k ≤ 3*S.ncard
  budget : ∀ t : ℕ, 2*k * (first A d (t+1)).ncard ≤
    (S.ncard - 2*k) * (90*k*Δ * (15*Δ)^t)

theorem topBudget {s m : ℕ} (hk : 0 < k) (mx : s ≤ 30*k*Δ)
    (bd : 2*k*m ≤ (s-2*k) * w) : m ≤ 15*Δ*w := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*k by omega)
  calc
    _ ≤ (s-2*k)*w := bd
    _ ≤ (30*k*Δ)*w := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

omit [Finite V] in
theorem whole (rt : Root G A S d k Δ) (hk : 0 < k) (mx : S.ncard ≤ 30*k*Δ)
    (t : ℕ) : (first A d t).ncard ≤ 90*k*Δ * (15*Δ)^t := by
  cases t with
  | zero =>
    rw [pow_zero,mul_one]
    have := rt.small
    nlinarith
  | succ t =>
    rw [pow_succ]
    exact (topBudget hk mx (rt.budget t)).trans (le_of_eq (by ring))

theorem enough (_hk : 0 < k) (hd : 0 < Δ) : k ≤ k*Δ :=
  Nat.le_mul_of_pos_right _ hd

theorem prefixRoot (hk : 0 < k) (hd : 0 < Δ) (lo : 5*k ≤ S.ncard)
    (sa : S ⊆ B) (ba : B ⊆ A) (db : Detached G A B)
    (sm : B.ncard ≤ 2*S.ncard) (sz : B.ncard ≤ 30*k)
    (lv : Levels G (A \ B) d (90*k*Δ) (15*Δ))
    (start : ∀ x ∈ frontier G A B, d x = 0)
    (tot : ∀ t, (first (A \ B) d t).ncard ≤ 90*k*Δ * (15*Δ)^t) :
    ∃ e, Root G A S e k Δ := by
  classical
  let e := fun x => if x ∈ B then 0 else d x + 1
  have yes : ∀ x ∈ B, e x = 0 := fun _ h => if_pos h
  have no : ∀ x ∉ B, e x = d x + 1 := fun _ h => if_neg h
  have cut : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → e x ≤ e y + 1 := by
    intro x xa y ya adj
    by_cases xb : x ∈ B
    · rw [yes x xb]; omega
    rw [no x xb]
    by_cases yb : y ∈ B
    · rw [start x ⟨⟨xa,xb⟩,y,yb,adj⟩]; omega
    rw [no y yb]
    have := lv.1 ⟨xa,xb⟩ ⟨ya,yb⟩ adj
    omega
  have small : (first A e 0).ncard ≤ B.ncard := by
    apply ncard_mono
    rintro x ⟨_,h⟩
    by_contra hn
    rw [no x hn] at h
    omega
  have sum : ∀ t, (first A e (t+1)).ncard ≤ 30*k + 90*k*Δ * (15*Δ)^t := by
    intro t
    have sb : first A e (t+1) ⊆ B ∪ first (A \ B) d t := by
      rintro x ⟨a,h⟩
      by_cases xb : x ∈ B
      · exact .inl xb
      rw [no _ xb] at h
      exact .inr ⟨⟨a,xb⟩,by omega⟩
    exact ((ncard_mono sb).trans (ncard_union_le _ _)).trans (Nat.add_le_add sz (tot t))
  have more := enough hk hd
  have lower : ∀ t, 3*(30*k) ≤ 90*k*Δ * (15*Δ)^t := by
    intro t
    apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0 < 15*Δ by omega) (n := t)))
    nlinarith
  refine ⟨e,⟨⟨fun {_ _} a b => cut _ a _ b,?_,?_⟩,fun _ h => yes _ (sa h),by omega,?_⟩⟩
  · intro x xa y ya z za xy xz ey ez
    have xb : x ∉ B := fun h => by have := yes x h; omega
    by_cases hy : e y = 0
    · have yb : y ∈ B := by by_contra hn; have := no y hn; omega
      have zb : z ∈ B := by by_contra hn; have := no z hn; omega
      exact monoL (db x xa xb y yb z zb xy xz) (fun u h => ⟨ba h,(yes u h).trans hy.symm⟩)
    have yb : y ∉ B := fun h => hy (yes _ h)
    have zb : z ∉ B := fun h => by have := yes z h; omega
    rw [no _ xb,no _ yb] at ey
    rw [no _ xb,no _ zb] at ez
    refine monoL (lv.2.1 x ⟨xa,xb⟩ y ⟨ya,yb⟩ z ⟨za,zb⟩ xy xz (by omega) (by omega)) ?_
    rintro u ⟨⟨a,b⟩,eq⟩
    exact ⟨a,by rw [no u b,no y yb,eq]⟩
  · intro C ca con b bot t
    cases b with
    | zero =>
      rw [zero_add]
      apply le_trans (ncard_mono (show first C e t ⊆ first A e t from fun _ h => ⟨ca h.1,h.2⟩))
      cases t with
      | zero => rw [pow_zero,mul_one]; nlinarith
      | succ t =>
        rw [pow_succ,← mul_assoc]
        have := sum t
        have := lower t
        nlinarith
    | succ b =>
      have cb : C ⊆ A \ B := fun x h =>
        ⟨ca h,fun a => by have := yes x a; have := bot x h; omega⟩
      have cc := lv.2.2 C cb con b (fun x h => by
        have := bot x h; rw [no _ (cb h).2] at this; omega) t
      apply le_trans _ cc
      apply ncard_mono
      rintro x ⟨a,h⟩
      rw [no x (cb a).2] at h
      exact ⟨a,by omega⟩
  · intro t
    have bound := Nat.mul_le_mul_left (2*k) (sum t)
    have ll := Nat.mul_le_mul_left k (lower t)
    apply le_trans _ (Nat.mul_le_mul_right _ (show 3*k ≤ S.ncard-2*k by omega))
    nlinarith only [bound,ll,Nat.zero_le (k*k)]

end Lax420267Proofs.Structural
end

/- Unite -/
section
open Lax420267.Graphs
namespace Lax420267Proofs.Structural
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Set
variable {S C T : Set V} {k Δ b w D : ℕ} {d : V → ℕ}

open Lax420267Proofs.Separators
variable [Finite V] {U L R : Set V} {e : V → ℕ}

theorem agreeLevels (lv : Levels G A d w D) (eq : ∀ x ∈ A, e x = d x) :
    Levels G A e w D := by
  refine ⟨?_,?_,?_⟩
  · intro x y a b adj
    rw [eq x a,eq y b]
    exact lv.1 a b adj
  · intro x a y b z c f g m n
    rw [eq x a,eq y b] at m
    rw [eq x a,eq z c] at n
    refine monoL (lv.2.1 _ a _ b _ c f g m n) ?_
    rintro u ⟨h,k⟩
    exact ⟨h,by rw [eq u h,k,eq _ b]⟩
  · intro C ca con b lo t
    have q := lv.2.2 C ca con b (fun x h => by rw [← eq x (ca h)]; exact lo _ h) t
    refine le_trans (Set.ncard_le_ncard ?_ ?_) q
    · rintro x ⟨a,h⟩
      exact ⟨a,by rw [← eq x (ca a)]; exact h⟩
    · exact Set.toFinite _

theorem unionLevels (side : Sides G A L R) (both : ∀ x ∈ L ∩ R, d x = 0)
    (ll : Levels G L d w D) (rr : Levels G R d w D)
    (tot : ∀ t, (first A d t).ncard ≤ w*D^t) : Levels G A d w D := by
  have la : L ⊆ A := side.1 ▸ subset_union_left
  have ra : R ⊆ A := side.1 ▸ subset_union_right
  refine ⟨?_,?_,?_⟩
  · intro x y a b e
    rcases side.2 x a y b e with h|h
    · exact ll.1 h.1 h.2 e
    · exact rr.1 h.1 h.2 e
  · intro x a y b z c f g m n
    rcases side.2 x a y b f with h|h <;> rcases side.2 x a z c g with j|j
    · exact monoL (ll.2.1 _ h.1 _ h.2 _ j.2 f g m n) (fun _ q => ⟨la q.1,q.2⟩)
    · have := both x ⟨h.1,j.1⟩; omega
    · have := both x ⟨j.1,h.1⟩; omega
    · exact monoL (rr.2.1 _ h.1 _ h.2 _ j.2 f g m n) (fun _ q => ⟨ra q.1,q.2⟩)
  · intro C ca con b lo t
    by_cases zero : b = 0
    · rw [zero,zero_add]
      exact le_trans (ncard_mono (fun _ h => ⟨ca h.1,h.2⟩ : first C d t ⊆ first A d t)) (tot t)
    have sub : C ⊆ L ∨ C ⊆ R := by
      by_cases cl : C ⊆ L
      · exact .inl cl
      obtain ⟨x,hx,nl⟩ := Set.not_subset.mp cl
      have xr := (show x ∈ L ∪ R by rw [side.1]; exact ca hx).resolve_left nl
      right
      intro y hy
      apply (con x hx y hy).2.2 (fun i => i ∈ R) xr
      intro i a j c e ir
      rcases side.2 i (ca a) j (ca c) e with p|p
      · have := both i ⟨p.1,ir⟩; have := lo i a; omega
      exact p.2
    exact sub.elim (fun h => ll.2.2 _ h con b lo t) (fun h => rr.2.2 _ h con b lo t)

def marks (S L R : Set V) := (S \ R) ∪ (L ∩ R)

theorem marksSize (sa : S ⊆ A) (eq : L ∪ R = A) :
    (marks S L R).ncard = (S \ R).ncard + (L ∩ R).ncard ∧
    (marks S L R).ncard + (marks S R L).ncard ≤ S.ncard + 2*(L ∩ R).ncard ∧
    S.ncard ≤ (marks S L R).ncard + (S \ L).ncard := by
  have dis : Disjoint (S \ R) (S \ L) := by
    refine disjoint_left.mpr ?_
    intro x h j
    have a := sa h.1
    rw [← eq] at a
    exact a.elim j.2 h.2
  have s : (S \ R) ∪ (S \ L) ⊆ S := fun _ h => h.elim And.left And.left
  have t : S ⊆ marks S L R ∪ (S \ L) := by
    intro x a
    by_cases xl : x ∈ L
    · by_cases xr : x ∈ R
      · exact .inl (.inr ⟨xl,xr⟩)
      exact .inl (.inl ⟨a,xr⟩)
    exact .inr ⟨a,xl⟩
  have ll : (marks S L R).ncard = (S \ R).ncard + (L ∩ R).ncard :=
    ncard_union_eq (disjoint_left.mpr (fun _ a b => a.2 b.2))
  have rr : (marks S R L).ncard = (S \ L).ncard + (R ∩ L).ncard :=
    ncard_union_eq (disjoint_left.mpr (fun _ a b => a.2 b.2))
  rw [inter_comm R L] at rr
  have n := ncard_mono s
  rw [ncard_union_eq dis] at n
  exact ⟨ll,by omega,(ncard_mono t).trans (ncard_union_le _ _)⟩

/-- Identify the two roots. The separator is included in both root bags.
Counting it once preserves the slack needed for the next induction step. -/
theorem rootsJoin (hk : 0 < k) (sa : S ⊆ A) (side : Sides G A L R)
    (mx : S.ncard ≤ 30*k*Δ) (cut : (L ∩ R).ncard ≤ k)
    (lo : 5*k ≤ (marks S L R).ncard) (ro : 5*k ≤ (marks S R L).ncard)
    (l : Root G L (marks S L R) d k Δ) (r : Root G R (marks S R L) e k Δ) :
    ∃ f, Root G A S f k Δ := by
  classical
  let f := fun x => if x ∈ L then d x else e x
  have fl : ∀ x ∈ L, f x = d x := fun _ h => if_pos h
  have both : ∀ x ∈ L ∩ R, f x = 0 :=
    fun x a => (fl x a.1).trans (l.start _ (.inr a))
  have fr : ∀ x ∈ R, f x = e x := by
    intro x a
    by_cases xl : x ∈ L
    · rw [both x ⟨xl,a⟩,r.start x (.inr ⟨a,xl⟩)]
    exact if_neg xl
  have eq : ∀ t, first A f t = first L d t ∪ first R e t := by
    intro t
    ext x
    simp only [first,← side.1, mem_ofPred_eq,mem_union]
    constructor
    · rintro ⟨a|a,h⟩
      · exact .inl ⟨a,by rwa [← fl x a]⟩
      · exact .inr ⟨a,by rwa [← fr x a]⟩
    · rintro (⟨a,h⟩|⟨a,h⟩)
      · exact ⟨.inl a,by rwa [fl x a]⟩
      · exact ⟨.inr a,by rwa [fr x a]⟩
  have s := (marksSize sa side.1).2.1
  have small : (first A f 0).ncard + 5*k ≤ 3*S.ncard := by
    have it : L ∩ R ⊆ first L d 0 ∩ first R e 0 :=
      fun x a => ⟨⟨a.1,(l.start _ (.inr a)).le⟩,⟨a.2,(r.start _ (.inr ⟨a.2,a.1⟩)).le⟩⟩
    have := ncard_mono it
    have := ncard_union_add_ncard_inter (first L d 0) (first R e 0)
    rw [eq]
    have := l.small; have := r.small
    omega
  have cost : ∀ t, 2*k * (first A f (t+1)).ncard ≤
      (S.ncard - 2*k) * (90*k*Δ * (15*Δ)^t) := by
    intro t
    rw [eq]
    apply le_trans (Nat.mul_le_mul_left _ (ncard_union_le _ _))
    rw [Nat.mul_add]
    apply le_trans (Nat.add_le_add (l.budget t) (r.budget t))
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨f,⟨unionLevels side both (agreeLevels l.levels fl) (agreeLevels r.levels fr) ?_,?_,small,cost⟩⟩
  · intro t
    cases t with
    | zero => rw [pow_zero,mul_one]; nlinarith
    | succ t =>
      rw [pow_succ]
      exact (topBudget hk mx (cost t)).trans (le_of_eq (by ring))
  · intro x a
    by_cases xl : x ∈ L
    · by_cases xr : x ∈ R
      · exact both _ ⟨xl,xr⟩
      exact (fl _ xl).trans (l.start _ (.inl ⟨a,xr⟩))
    exact (show f x = e x from if_neg xl).trans (r.start _ (.inl ⟨a,xl⟩))

end Lax420267Proofs.Structural
end

/- Tree -/
section
open Lax420267.Graphs
namespace Lax420267Proofs.Structural
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Set
variable {S C T : Set V} {k Δ b w D : ℕ} {d : V → ℕ}

open Lax420267Proofs.Separators
variable [Finite V] {U L R : Set V} {e : V → ℕ}

theorem halfSize (hk : 0 < k) (sa : S ⊆ A) (eq : L ∪ R = A) (sz : 15*k ≤ S.ncard)
    (cut : (L ∩ R).ncard ≤ k) (bl : 3*(S \ L).ncard ≤ 2*S.ncard)
    (br : 3*(S \ R).ncard ≤ 2*S.ncard) :
    marks S L R ⊆ L ∧ L ⊆ A ∧ L.ncard < A.ncard ∧
    5*k ≤ (marks S L R).ncard ∧ (marks S L R).ncard ≤ S.ncard := by
  obtain ⟨c,_,b⟩ := marksSize sa eq
  have la : L ⊆ A := eq ▸ subset_union_left
  refine ⟨?_,la,ncard_lt_ncard ⟨la,?_⟩,by omega,by omega⟩
  · rintro x (a|a)
    · exact (show x ∈ L ∪ R by rw [eq]; exact sa a.1).resolve_right a.2
    exact a.1
  · intro al
    have sb : S ⊆ marks S L R := by
      intro x a
      by_cases h : x ∈ R
      · exact .inr ⟨al (sa a),h⟩
      exact .inl ⟨a,h⟩
    have := ncard_mono sb
    omega

theorem singleLevels (G : SimpleGraph V) (sz : A.ncard ≤ w) (hd : 0 < D) :
    Levels G A (fun _ => 0) w D := by
  refine ⟨fun _ _ _ _ _ => Nat.zero_le _,?_,?_⟩
  · intro _ _ _ _ _ _ _ _ h
    simp at h
  · intro C ca _ b _ t
    apply le_trans _ (Nat.le_mul_of_pos_right w (Nat.pow_pos hd))
    exact (ncard_mono (show first C (fun _ => 0) (b+t) ⊆ A from
      fun _ h => ca h.1)).trans sz

theorem withRoot (hk : 0 < k) (hd : 0 < Δ) (deg : DegreeAtMost G Δ)
    (sep : Balanced G U k) (au : A ⊆ U) (sa : S ⊆ A)
    (lo : 5*k ≤ S.ncard) (mx : S.ncard ≤ 30*k*Δ) :
    ∃ d, Root G A S d k Δ := by
  induction h : A.ncard using Nat.strong_induction_on generalizing A S with
  | h n ih =>
    by_cases sz : 15*k ≤ S.ncard
    · obtain ⟨L,R,side,cut,bl,br⟩ := sep A au S sa sz
      obtain ⟨ml,la,lt,lo',hi'⟩ := halfSize hk sa side.1 sz cut bl br
      obtain ⟨mr,ra,rt,ro',rh'⟩ := halfSize hk sa ((union_comm R L).trans side.1) sz
        (by rwa [inter_comm]) br bl
      obtain ⟨d,l⟩ := ih _ (lt.trans_eq h) (la.trans au) ml lo' (hi'.trans mx) rfl
      obtain ⟨e,r⟩ := ih _ (rt.trans_eq h) (ra.trans au) mr ro' (rh'.trans mx) rfl
      exact rootsJoin hk sa side mx cut lo' ro' l r
    obtain ⟨B,sb,ba,sm,db⟩ := detach G sa
    have more := enough hk hd
    have hi : B.ncard ≤ 30*k := by omega
    have fsz : (frontier G A B).ncard ≤ 30*k*Δ :=
      (frontierSize deg).trans (Nat.mul_le_mul_right _ hi)
    have fa : frontier G A B ⊆ A \ B := fun _ h => h.1
    have lt : (A \ B).ncard < n := by
      have := ncard_sdiff_add_ncard_of_subset ba
      have := ncard_mono sb
      omega
    by_cases big : 5*k ≤ (A \ B).ncard
    · let m := max (5*k) (frontier G A B).ncard
      have hma : m ≤ (A \ B).ncard := max_le big (ncard_mono fa)
      have hmm : m ≤ 30*k*Δ := max_le (by nlinarith) fsz
      obtain ⟨T,ft,ta,te⟩ := exists_subsuperset_card_eq fa (le_max_right _ _) hma
      have lower : 5*k ≤ T.ncard := te ▸ le_max_left _ _
      have upper := te.le.trans hmm
      obtain ⟨d,rt⟩ := ih _ lt (sdiff_subset.trans au) ta lower upper rfl
      exact prefixRoot hk hd lo sb ba db sm hi rt.levels (fun _ h => rt.start _ (ft h))
        (whole rt hk upper)
    have small : (A \ B).ncard ≤ 90*k*Δ := by nlinarith
    apply prefixRoot hk hd lo sb ba db sm hi
      (singleLevels G small (show 0 < 15*Δ by omega)) (fun _ _ => rfl)
    intro t
    apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    exact (ncard_mono (show first (A \ B) (fun _ => 0) t ⊆ A \ B from
      fun _ h => h.1)).trans small

/--
Recursively split a large set of marked vertices across a balanced separation.
For a small set, detach the root and recurse on its external neighbourhood.
The count of vertices in the first levels keeps track of branching without
introducing a separate indexing tree.
-/
theorem detached {V : Type} [Finite V] {G : SimpleGraph V} {U : Set V}
    {k Δ : ℕ} (hk : 0 < k) (hd : 0 < Δ)
    (deg : DegreeAtMost G Δ) (sep : Balanced G U k) :
    ∃ d : V → ℕ, Levels G U d (90*k*Δ) (15*Δ) := by
  have := enough hk hd
  by_cases big : 5*k ≤ U.ncard
  · obtain ⟨S,sa,eq⟩ := exists_subset_card_eq big
    obtain ⟨d,r⟩ := withRoot hk hd deg sep Subset.rfl sa eq.ge (by nlinarith)
    exact ⟨d,r.levels⟩
  exact ⟨_,singleLevels G (by nlinarith) (by omega)⟩

end Lax420267Proofs.Structural
end

/- Power -/
section
namespace Lax420267Proofs.Structural

/-- A seventh power of the component mass controls the square of the
exponential height. All comparisons are performed in the natural numbers. -/
def Budget (d m : ℕ) : Prop := 2 ^ (2*d) ≤ (4*m)^7

theorem budgetMono {d m n : ℕ} (h : Budget d m) (hm : m ≤ n) : Budget d n :=
  Nat.le_trans h (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hm) 7)

theorem budgetSmall {d m : ℕ} (hd : d ≤ 7) (hm : 0 < m) : Budget d m := by
  apply budgetMono (m := 1) _ hm
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2*d ≤ 14 by omega)) (by decide)

theorem budgetJoin {d p q a b m : ℕ} (hd : 2*d ≤ p+q+7)
    (ha : Budget p a) (hb : Budget q b) (hm : a+b ≤ m) : Budget d m := by
  apply budgetMono (m := a+b) _ hm
  unfold Budget at *
  apply Nat.mul_self_le_mul_self_iff.mp
  have ag : 4*a*b ≤ (a+b)*(a+b) := by
    rcases Nat.le_total a b with h|h
    · nlinarith [Nat.mul_le_mul h h]
    · nlinarith [Nat.mul_le_mul h h]
  calc
    _ = 2^(2*d + 2*d) := (Nat.pow_add ..).symm
    _ ≤ 2^(2*(p+q+7)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^(2*p)*2^(2*q)*4^7 := by
      rw [show 2*(p+q+7) = 2*p+2*q+14 by omega, Nat.pow_add, Nat.pow_add, show (2:ℕ)^14 = 4^7 by decide]
    _ ≤ (4*a)^7*(4*b)^7*4^7 := Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb)
    _ = (4*a*(4*b)*4)^7 := by rw [← Nat.mul_pow, ← Nat.mul_pow]
    _ ≤ (4*(a+b)*(4*(a+b)))^7 := Nat.pow_le_pow_left (by nlinarith) _
    _ = _ := Nat.mul_pow .. 

open Lax420267Proofs.Geometry

theorem budgetBound {d m : ℕ} (h : Budget d m) : d ≤ 7 + rise m := by
  unfold Budget at h
  rw [Nat.mul_pow] at h
  have q : 2 ^ (2*d) ≤ 2 ^ (14 + Nat.clog 2 (m^7)) := by
    rw [Nat.pow_add]
    exact h.trans (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _))
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp q
  unfold rise
  omega

end Lax420267Proofs.Structural
end

/- Merge -/
section
open Lax420267.Graphs
namespace Lax420267Proofs.Structural
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

variable [Finite V] {S C : Set V}

/-- A region with entrance vertices, and an integer height vanishing off
the region. The entrances in each current component are its mass. -/
structure Gauge (G : SimpleGraph V) (A S : Set V) where
  region : Set V
  mark : Set V
  ht : V → ℕ
  slow : Slow G A ht
  zero : ∀ x ∈ S, ht x = 0
  out : ∀ x ∈ A, x ∉ region → ht x = 0
  seed : ∀ x ∈ S, x ∈ region → x ∈ mark
  enter : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → x ∉ region → y ∈ region → y ∈ mark

/-- A partial closure obeys the height budget for every gauge simultaneously.
This allows the same construction to control both depth and layer coordinates. -/
def Good (G : SimpleGraph V) (A S C : Set V) : Prop :=
  S ⊆ C ∧ C ⊆ A ∧ ∀ g : Gauge G A S, ∀ x ∈ C, x ∈ g.region →
    Budget (g.ht x) (comp G C x ∩ g.mark).ncard

def Separated (G : SimpleGraph V) (A C : Set V) : Prop :=
  ∀ (v : ℕ → V) (l u : ℕ), l ≤ u → u ≤ l+7 → Steps G v l u →
    Inside A v l u → v l ∈ C → v u ∈ C → Link G C (v l) (v u)

theorem crossMass {D : Set V} (da : D ⊆ A) (g : Gauge G A S)
    (h : Link G D x y) (hx : x ∉ g.region) (hy : y ∈ g.region) :
    0 < (comp G D y ∩ g.mark).ncard := by
  apply (Set.ncard_pos).mpr
  by_contra hn
  have hh : Link G (comp G D y) x y :=
    connComp G D y _ (symL h) _ (reflL G h.2.1)
  apply hh.2.2 (fun t => t ∉ g.region) hx _ hy
  intro i hi j hj e ni rj
  exact hn ⟨j,hj,g.enter i (da hi.2.1) j (da hj.2.1) e ni rj⟩

theorem joinMass {D : Set V} (cd : C ⊆ D) (nx : ¬ Link G C x y)
    (ex : Link G D z x) (ey : Link G D z y) (T : Set V) :
    (comp G C x ∩ T).ncard + (comp G C y ∩ T).ncard ≤ (comp G D z ∩ T).ncard := by
  have dis : Disjoint (comp G C x ∩ T) (comp G C y ∩ T) :=
    Set.disjoint_left.mpr fun _ a b => nx (transL a.1 (symL b.1))
  rw [← Set.ncard_union_eq dis]
  apply Set.ncard_mono
  rintro t (a|a)
  · exact ⟨transL ex (monoL a.1 cd),a.2⟩
  · exact ⟨transL ey (monoL a.1 cd),a.2⟩

def track (v : ℕ → V) (l u : ℕ) := {x | ∃ i, l ≤ i ∧ i ≤ u ∧ v i = x}

theorem mergeGood (gc : Good G A S C) (st : Steps G v l u) (va : Inside A v l u)
    (short : u ≤ l+7) (cl : v l ∈ C) (cu : v u ∈ C) (ne : ¬ Link G C (v l) (v u)) :
    Good G A S (C ∪ track v l u) := by
  let D := C ∪ track v l u
  have cd : C ⊆ D := Set.subset_union_left
  have da : D ⊆ A := by
    rintro z (h|⟨i,a,b,rfl⟩)
    · exact gc.2.1 h
    · exact va i a b
  refine ⟨gc.1.trans cd, da, ?_⟩
  rintro g z (h|⟨i,a,b,rfl⟩) hz
  · apply budgetMono (gc.2.2 g z h hz)
    exact Set.ncard_mono fun _ k => ⟨monoL k.1 cd,k.2⟩
  have vd : Inside D v l u := fun j c d => Or.inr ⟨j,c,d,rfl⟩
  have ll := walkL (subSteps st le_rfl b) (subIn vd le_rfl b) a
  have rr := walkL (subSteps st a le_rfl) (subIn vd a le_rfl) b
  have left := slope g.slow (subSteps st le_rfl b) (subIn va le_rfl b) a
  have right := slope g.slow (subSteps st a le_rfl) (subIn va a le_rfl) b
  by_cases le : v l ∈ g.region
  · by_cases ri : v u ∈ g.region
    · exact budgetJoin (by omega) (gc.2.2 g _ cl le) (gc.2.2 g _ cu ri)
        (joinMass cd ne (symL ll) rr g.mark)
    · have := g.out _ (gc.2.1 cu) ri
      exact budgetSmall (by omega) (crossMass da g (symL rr) ri hz)
  · have := g.out _ (gc.2.1 cl) le
    exact budgetSmall (by omega) (crossMass da g ll le hz)

end Lax420267Proofs.Structural
end

/- Pairs -/
section
open Lax420267.Graphs
namespace Lax420267Proofs.Structural
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Set
variable {S C T : Set V} {k Δ b w D : ℕ} {d : V → ℕ}

open Lax420267Proofs.Separators
variable [Finite V] {U L R : Set V} {e : V → ℕ}

open Lax420267Proofs.Geometry

def cell (A : Set V) (d : V → ℕ) (x : V) :=
  {y | y ∈ A ∧ (d y + 1)/2 = (d x + 1)/2}

def pairs (G : SimpleGraph V) (A : Set V) (d : V → ℕ) (x : V) :=
  comp G (cell A d x) x

omit [Finite V] in
theorem pairEq (h : Link G (cell A d x) x y) :
    pairs G A d x = pairs G A d y := by
  have eq : cell A d y = cell A d x := by unfold cell; rw [h.2.1.2]
  unfold pairs
  rw [eq,eqComp h]

theorem pairParts (lv : Levels G A d w D) : Parts G A (pairs G A d) (w*D) := by
  intro x hx
  let C := pairs G A d x
  let b := 2*((d x+1)/2)-1
  have h : ∀ y ∈ C, y ∈ A ∧ b ≤ d y ∧ d y ≤ b+1 := by
    intro y hy
    obtain ⟨a,k⟩ := hy.2.1
    unfold b
    exact ⟨a,by omega,by omega⟩
  refine ⟨reflL _ ⟨hx,rfl⟩,fun y a => (h _ a).1,?_,connComp _ _ _,fun _ a => (pairEq a).symm⟩
  have bound := lv.2.2 C (fun _ a => (h _ a).1) (connComp _ _ _) b (fun _ a => (h _ a).2.1) 1
  rw [pow_one] at bound
  exact le_trans (ncard_mono (show C ⊆ {y | y ∈ C ∧ d y ≤ b+1} from
    fun _ a => ⟨a,(h _ a).2.2⟩)) bound

omit [Finite V] in
theorem pairBlock (lv : Levels G A d w D) : Blocking G A (pairs G A d) 2 := by
  intro v l u st va cl
  by_contra hn
  have dif : ∀ i, l ≤ i → i < u → (d (v i)+1)/2 ≠ (d (v (i+1))+1)/2 := by
    intro i a b eq
    exact cl i (i+1) a (by omega) b (pairEq (edgeL ⟨va _ a b.le,rfl⟩
      ⟨va _ (by omega) b,eq.symm⟩ (st i a b)))
  have diff : ∀ i, l ≤ i → i < u →
      d (v i) ≤ d (v (i+1)) + 1 ∧ d (v (i+1)) ≤ d (v i) + 1 := by
    intro i a b
    exact ⟨lv.1 (va _ a b.le) (va _ (by omega) b) (st _ a b),
           lv.1 (va _ (by omega) b) (va _ a b.le) (st _ a b).symm⟩
  have no : ∀ i, l ≤ i → i+2 ≤ u → d (v (i+1)) = d (v i)+1 →
      d (v (i+1)) = d (v (i+2))+1 → False := by
    intro i a b m n
    have link := lv.2.1 _ (va (i+1) (by omega) (by omega)) _ (va i a (by omega))
      _ (va (i+2) (by omega) b) (st i a (by omega)).symm (st (i+1) (by omega) b) m n
    apply cl _ _ a (show i < i+2 by omega) b
    exact pairEq (monoL link fun y h => ⟨h.1,by rw [h.2]⟩)
  have := diff l le_rfl (by omega)
  have := diff (l+1) (by omega) (by omega)
  have := diff (l+2) (by omega) (by omega)
  have := dif l le_rfl (by omega)
  have := dif (l+1) (by omega) (by omega)
  have := dif (l+2) (by omega) (by omega)
  have e1 : d (v (l+1+1)) = d (v (l+2)) := rfl
  have e2 : d (v (l+1+2)) = d (v (l+2+1)) := rfl
  by_cases a : d (v (l+1)) = d (v l)+1
  · exact no l le_rfl (by omega) a (by omega)
  exact no (l+1) (by omega) (by omega) (by omega) (by omega)

end Lax420267Proofs.Structural
end

/- Contract -/
section
open Lax420267.Graphs
namespace Lax420267Proofs.Structural
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Set
variable {S C T : Set V} {k Δ b w D : ℕ} {d : V → ℕ}

open Lax420267Proofs.Separators
variable [Finite V] {U L R : Set V} {e : V → ℕ}

variable {q : V → Set V} {p : Set V → Set (Set V)} {M : ℕ}

def contract (G : SimpleGraph V) (A : Set V) (q : V → Set V) : SimpleGraph (Set V) where
  Adj B C := B ≠ C ∧ B ∈ q '' A ∧ C ∈ q '' A ∧ ∃ x ∈ B, ∃ y ∈ C, G.Adj x y
  symm := ⟨by
    rintro B C ⟨h,a,b,x,xb,y,yc,e⟩
    exact ⟨Ne.symm h,b,a,y,yc,x,xb,e.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Finite V] in
theorem partInfo (pp : Parts G A q M) (h : B ∈ q '' A) :
    B ⊆ A ∧ B.ncard ≤ M ∧ ConnectedIn G B ∧ ∀ x ∈ B, q x = B := by
  obtain ⟨x,hx,rfl⟩ := h
  exact (pp x hx).2

theorem contractDeg (pp : Parts G A q M) (deg : DegreeAtMost G Δ) :
    DegreeAtMost (contract G A q) (M*Δ) := by
  intro B
  by_cases h : B ∈ q '' A
  · have s : {C | (contract G A q).Adj B C} ⊆ q '' (frontier G A B) := by
      rintro C ⟨ne,b,c,x,xb,y,yc,e⟩
      have hy := (partInfo pp c).2.2.2 _ yc
      have ny : y ∉ B := fun a => ne (((partInfo pp b).2.2.2 _ a).symm.trans hy)
      exact ⟨y,⟨⟨(partInfo pp c).1 yc,ny⟩,x,xb,e.symm⟩,hy⟩
    exact (ncard_mono s).trans ((ncard_image_le).trans
      ((frontierSize deg).trans (Nat.mul_le_mul_right _ (partInfo pp h).2.1)))
  have eq : {C | (contract G A q).Adj B C} = ∅ :=
    eq_empty_of_forall_notMem fun _ e => h e.2.1
  rw [eq,ncard_empty]; omega

def expand (A : Set V) (q : V → Set V) (B : Set (Set V)) := {x | x ∈ A ∧ q x ∈ B}

omit [Finite V] in
theorem expandConn (pp : Parts G A q M) {H : Set (Set V)}
    (sub : H ⊆ q '' A) (con : ConnectedIn (contract G A q) H) :
    ConnectedIn G (expand A q H) := by
  rintro x ⟨a,b⟩ y ⟨c,e⟩
  have sm : ∀ i ∈ H, i ⊆ expand A q H := by
    intro i hi u h
    obtain ⟨ia,_,_,it⟩ := partInfo pp (sub hi)
    exact ⟨ia h,(it _ h).symm ▸ hi⟩
  have hh : ∀ z ∈ q y, Link G (expand A q H) x z := by
    apply (con _ b _ e).2.2 (fun i => ∀ z ∈ i, Link G (expand A q H) x z)
    · exact fun _ h => monoL ((pp _ a).2.2.2.1 _ (pp _ a).1 _ h) (sm _ b)
    rintro i hi j hj ⟨_,_,_,u,ui,v,vj,adj⟩ ih z zj
    have link := (partInfo pp (sub hj)).2.2.1 _ vj _ zj
    exact transL (ih _ ui) (transL (edgeL (sm _ hi ui) (sm _ hj vj) adj)
      (monoL link (sm _ hj)))
  exact hh _ (pp _ c).1

theorem liftPairs (pp : Parts G A q M)
    (pq : Parts (contract G A q) (q '' A) p w)
    (bl : Blocking (contract G A q) (q '' A) p 2) :
    ∃ f, Parts G A f (w*M) ∧ Blocking G A f 2 ∧ ∀ x ∈ A, ∀ y ∈ q x, f x = f y := by
  let f := fun x => expand A q (p (q x))
  refine ⟨f,?_,?_,?_⟩
  · intro x a
    obtain ⟨h,sub,sz,con,eq⟩ := pq _ (mem_image_of_mem q a)
    refine ⟨⟨a,h⟩,fun _ b => b.1,?_,expandConn pp sub con,?_⟩
    · refine le_trans ?_ (Nat.mul_le_mul_right M sz)
      exact coverSize _ (fun i => i) (fun i hi => (partInfo pp (sub hi)).2.1)
        (fun y hy => ⟨q y,hy.2,(pp y hy.1).1⟩)
    · intro y b
      exact congrArg (expand A q) (eq _ b.2)
  · intro v l u st va cl
    apply bl (q ∘ v) l u
    · intro i a b
      have hi := va i a b.le
      have hj := va (i+1) (by omega) b
      refine ⟨?_,mem_image_of_mem q hi,mem_image_of_mem q hj,_,(pp _ hi).1,
        _,(pp _ hj).1,st i a b⟩
      exact fun e => cl i _ a (lt_add_one _) b (congrArg (fun t => expand A q (p t)) e)
    · exact fun i a b => mem_image_of_mem q (va i a b)
    · exact fun i j a b c e => cl i j a b c (congrArg (expand A q) e)
  · intro x a y b
    exact congrArg (fun t => expand A q (p t)) ((pp _ a).2.2.2.2 y b).symm

end Lax420267Proofs.Structural
end

/- Balance -/
section
open Lax420267.Graphs
namespace Lax420267Proofs.Structural
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Set
variable {S C T : Set V} {k Δ b w D : ℕ} {d : V → ℕ}

open Lax420267Proofs.Separators
variable [Finite V] {U L R : Set V} {e : V → ℕ}

open Lax420267Proofs.Transversal

def WholeParts (G : SimpleGraph V) (A X : Set V) :=
  X ⊆ A ∧ ∀ x ∈ X, ∀ y ∈ A, G.Adj x y → y ∈ X

omit [Finite V] in
theorem lump (G : SimpleGraph V) (A : Set V) (x : V) :
    WholeParts G A (comp G A x) :=
  ⟨compSub _ _ _,fun _ a _ b e => transL a (edgeL a.2.1 b e)⟩

theorem chooseSide (G : SimpleGraph V) (A S : Set V)
    (light : ∀ x ∈ A, 2 * (S ∩ comp G A x).ncard ≤ S.ncard) :
    ∃ X, WholeParts G A X ∧ 3*(S ∩ X).ncard ≤ 2*S.ncard ∧
      (S.ncard ≤ 3*(S ∩ X).ncard ∨ A ⊆ X) := by
  classical
  by_cases large : ∃ x ∈ A, S.ncard ≤ 3*(S ∩ comp G A x).ncard
  · obtain ⟨x,a,b⟩ := large
    have := light x a
    exact ⟨_,lump G A x,by omega,.inl b⟩
  let ok := fun X => WholeParts G A X ∧ 3*(S ∩ X).ncard ≤ 2*S.ncard
  have ex : ∃ n, ∃ X, ok X ∧ Xᶜ.ncard = n := by
    refine ⟨_,∅,⟨⟨empty_subset _,fun _ h => False.elim h⟩,?_⟩,rfl⟩
    simp
  obtain ⟨X,⟨hx,small⟩,eq⟩ := Nat.find_spec ex
  refine ⟨X,hx,small,or_iff_not_imp_left.mpr ?_⟩
  intro hn x a
  by_contra nx
  let Y := comp G A x
  have b := lump G A x
  have h : ¬ S.ncard ≤ 3*(S ∩ Y).ncard := fun h => large ⟨x,a,h⟩
  have good : ok (X ∪ Y) := by
    refine ⟨⟨union_subset hx.1 b.1,?_⟩,?_⟩
    · rintro i (m|m) j c e
      · exact .inl (hx.2 _ m _ c e)
      · exact .inr (b.2 _ m _ c e)
    · rw [inter_union_distrib_left]
      have := ncard_union_le (S ∩ X) (S ∩ Y)
      omega
  have lt : (X ∪ Y)ᶜ ⊂ Xᶜ :=
    ⟨fun _ h k => h (Or.inl k),fun k => k nx (Or.inr (reflL G a))⟩
  have := Nat.find_min' ex ⟨_,good,rfl⟩
  have := ncard_lt_ncard lt
  omega

/--
Hit all connected sets with more than half of the marks. Group the remaining
components into two sides.
-/
theorem balanced {V : Type} [Finite V] {G : SimpleGraph V} {U : Set V} {k : ℕ}
    (thin : Thin G U k) : Balanced G U k := by
  intro A au S sa _
  let F := {C | C ⊆ A ∧ ConnectedIn G C ∧ S.ncard < 2*(S ∩ C).ncard}
  have family : Family G U F := by
    refine ⟨fun _ h => ⟨h.1.trans au,h.2.1⟩,?_⟩
    rintro X ⟨_,_,a⟩ Y ⟨_,_,b⟩
    by_contra hn
    have dis : Disjoint (S ∩ X) (S ∩ Y) :=
      disjoint_left.mpr fun x h j => hn ⟨x,h.2,j.2⟩
    have h := ncard_mono (union_subset (inter_subset_left (s := S) (t := X))
      (inter_subset_left (s := S) (t := Y)))
    rw [ncard_union_eq dis] at h
    omega
  obtain ⟨T,_,tk,hit⟩ := thin F family
  have light : ∀ x ∈ A \ T, 2*(S ∩ comp G (A \ T) x).ncard ≤ S.ncard := by
    intro x _
    by_contra hn
    have h : comp G (A \ T) x ∈ F :=
      ⟨(compSub _ _ _).trans sdiff_subset,connComp _ _ _,by omega⟩
    obtain ⟨y,a,b⟩ := hit _ h
    exact a.2.1.2 b
  obtain ⟨X,hx,big,low⟩ := chooseSide G (A \ T) S light
  let L := A \ X
  let R := X ∪ (A ∩ T)
  refine ⟨L,R,⟨?_,?_⟩,?_,?_,?_⟩
  · exact Subset.antisymm (union_subset sdiff_subset (union_subset
      (hx.1.trans sdiff_subset) inter_subset_left))
      (fun x a => by by_cases h : x ∈ X; exact .inr (.inl h); exact .inl ⟨a,h⟩)
  · have near : ∀ x ∈ X, ∀ y ∈ A, G.Adj x y → y ∈ R := by
      intro x a y b e
      by_cases c : y ∈ T
      · exact .inr ⟨b,c⟩
      exact .inl (hx.2 x a y ⟨b,c⟩ e)
    intro x a y b e
    by_cases c : x ∈ X
    · exact .inr ⟨.inl c,near _ c _ b e⟩
    by_cases f : y ∈ X
    · exact .inr ⟨near _ f _ a e.symm,.inl f⟩
    exact .inl ⟨⟨a,c⟩,⟨b,f⟩⟩
  · exact (ncard_mono (show L ∩ R ⊆ T from
      fun _ h => (h.2.resolve_left h.1.2).2)).trans tk
  · have sub : S \ L ⊆ S ∩ X :=
      fun x h => ⟨h.1,by by_contra n; exact h.2 ⟨sa h.1,n⟩⟩
    have := ncard_mono sub
    omega
  · rcases low with low|low
    · have h := ncard_mono (show S \ R ⊆ S \ (S ∩ X) from
        fun x a => ⟨a.1,fun c => a.2 (.inl c.2)⟩)
      have := ncard_sdiff_add_ncard_of_subset (show S ∩ X ⊆ S from inter_subset_left)
      omega
    · have e : S \ R = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro x ⟨a,b⟩
        exact b (.inl (low ⟨sa a,fun c => b (.inr ⟨sa a,c⟩)⟩))
      simp [e]

end Lax420267Proofs.Structural
end

/- Breadth -/
section
open Lax420267.Graphs Lax420267.Sphere Lax420267Proofs.Transversal
open Set
namespace Lax420267Proofs.Structural
variable {W E F : Type} {x y z : W} {edge : E → Set W} {U : Set E}

/-- An endpoint reachable in exactly n steps. -/
inductive Arrive (G : SimpleGraph W) (r : W) : ℕ → W → Prop
  | start : Arrive G r 0 r
  | step {n x y} : Arrive G r n x → G.Adj x y → Arrive G r (n+1) y

structure Breadth (edge : E → Set W) (U : Set E) where
  root : W
  h : W → ℕ
  p : W → W
  pick : W → E
  low : h root = 0
  slow : Layering (graph edge U) h
  down : ∀ x, x ≠ root → h x = h (p x)+1
  tree : ∀ x, x ≠ root → pick x ∈ U ∧ edge (pick x) = {x,p x}

theorem breadth [Nonempty E] (r : W) (pa : ∀ e, (edge e).ncard = 2)
    (con : ConnectedIn (graph edge U) univ) : Nonempty (Breadth edge U) := by
  classical
  let G := graph edge U
  have reach : ∀ x, ∃ n, Arrive G r n x := by
    intro x
    apply (con r trivial x trivial).2.2 (fun z => ∃ n, Arrive G r n z) ⟨0,.start⟩
    rintro a _ b _ e ⟨n,h⟩
    exact ⟨n+1,.step h e⟩
  let h := fun x => Nat.find (reach x)
  have low : h r = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (reach r) Arrive.start)
  have sl : Layering G h := fun {x y} e =>
    Nat.find_min' (reach x) (Arrive.step (Nat.find_spec (reach y)) e.symm)
  have par : ∀ x, ∃ y a, x ≠ r → h x = h y + 1 ∧ a ∈ U ∧ edge a = {x,y} := by
    intro x
    by_cases rx : x = r
    · exact ⟨r,Classical.arbitrary E,fun n => False.elim (n rx)⟩
    have pr : ∀ n z, Arrive G r n z → z ≠ r → n = h z →
        ∃ y a, h z = h y + 1 ∧ a ∈ U ∧ edge a = {z,y} := by
      intro n z w nr hn
      cases w with
      | start => exact False.elim (nr rfl)
      | @step m y _ w e =>
        have b : h y ≤ m := Nat.find_min' (reach y) w
        have c := sl e.symm
        obtain ⟨ne,a,au,ya,za⟩ := e
        have sub : ({z,y} : Set W) ⊆ edge a := insert_subset za (singleton_subset_iff.mpr ya)
        have fin := finite_of_ncard_pos (show 0 < (edge a).ncard by rw [pa]; decide)
        exact ⟨y,a,by omega,au,(eq_of_subset_of_ncard_le sub
          (by rw [pa,ncard_pair ne.symm]) fin).symm⟩
    obtain ⟨y,a,t⟩ := pr _ x (Nat.find_spec (reach x)) rx rfl
    exact ⟨y,a,fun _ => t⟩
  choose p q s using par
  exact ⟨⟨r,h,p,q,low,sl,fun x n => (s x n).1,fun x n => (s x n).2⟩⟩

namespace Breadth
variable (b : Breadth edge U)
def used (b : Breadth edge U) := b.pick '' (univ \ {b.root})

theorem sub : b.used ⊆ U := by
  rintro _ ⟨x,a,rfl⟩
  exact (b.tree x a.2).1

theorem picked {a : E} (h : a ∈ b.used) (xe : x ∈ edge a) (ye : y ∈ edge a)
    (ne : x ≠ y) : (b.p x = y ∧ b.h x = b.h y + 1) ∨
    (b.p y = x ∧ b.h y = b.h x + 1) := by
  obtain ⟨z,hz,rfl⟩ := h
  have hh := b.down z hz.2
  rw [(b.tree z hz.2).2] at xe ye
  simp only [mem_insert_iff,mem_singleton_iff] at xe ye
  rcases xe with rfl|rfl <;> rcases ye with rfl|rfl <;> simp_all

theorem size [Finite W] : b.used.ncard + 1 = Nat.card W := by
  have inj : InjOn b.pick (univ \ {b.root}) := by
    intro x a y c e
    have p := (b.tree x a.2).2
    rw [e,(b.tree y c.2).2] at p
    have hx : x ∈ ({y,b.p y} : Set W) := p.symm ▸ (mem_insert _ _)
    have hy : y ∈ ({x,b.p x} : Set W) := p ▸ (mem_insert _ _)
    simp only [mem_insert_iff,mem_singleton_iff] at hx hy
    by_contra ne
    have f := b.down x a.2; have g := b.down y c.2
    rw [← hy.resolve_left (Ne.symm ne)] at f
    rw [← hx.resolve_left ne] at g
    omega
  unfold used
  rw [inj.ncard_image]
  have h := ncard_sdiff_add_ncard_of_subset (show ({b.root} : Set W) ⊆ univ from subset_univ _)
  rwa [ncard_singleton,ncard_univ] at h

end Breadth
end Lax420267Proofs.Structural
end

/- Helly -/
section
open Lax420267.Graphs Lax420267.Sphere Lax420267Proofs.Transversal
open Set
namespace Lax420267Proofs.Structural
variable {W E F : Type} {x y z : W} {edge : E → Set W} {U : Set E}

namespace Breadth
variable (b : Breadth edge U)

inductive Anc (b : Breadth edge U) (x : W) : W → Prop
  | self : Anc b x x
  | child {y : W} : y ≠ b.root → Anc b x (b.p y) → Anc b x y

theorem upper (a : b.Anc x y) : b.h x ≤ b.h y := by
  induction a with
  | self => exact Nat.le_refl _
  | @child z nr _ ih => have := b.down z nr; omega

theorem common (a : b.Anc x z) (c : b.Anc y z) (eq : b.h x = b.h y) : x = y := by
  induction a with
  | self =>
    cases c with
    | self => rfl
    | child nr h => have := b.upper h; have := b.down _ nr; omega
  | @child t nr h ih =>
    cases c with
    | self => have := b.upper h; have := b.down _ nr; omega
    | child _ f => exact ih f

theorem rootAnc (x : W) : b.Anc b.root x := by
  induction n : b.h x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h : x = b.root
    · rw [h]; exact .self
    have := b.down x h
    exact .child h (ih _ (by omega : b.h (b.p x) < _) _ rfl)

theorem stepUp (a : b.Anc x y) (ne : y ≠ x) : b.Anc x (b.p y) := by
  cases a with
  | self => exact False.elim (ne rfl)
  | child _ f => exact f

theorem initial {A : Set W} (tree : b.used = U)
    (con : ConnectedIn (graph edge U) A) (hx : x ∈ A)
    (lo : ∀ i ∈ A, b.h x ≤ b.h i) (hy : y ∈ A) :
    b.Anc x y ∧ ∀ z, b.Anc z y → b.h x ≤ b.h z → z ∈ A := by
  apply (con _ hx _ hy).2.2 (fun t =>
    b.Anc x t ∧ ∀ z, b.Anc z t → b.h x ≤ b.h z → z ∈ A)
  · refine ⟨.self,fun z a h => ?_⟩
    have := b.common a .self (Nat.le_antisymm (b.upper a) h)
    exact this.symm ▸ hx
  rintro i hi j hj ⟨ne,e,u,ie,je⟩ ⟨a,c⟩
  rcases b.picked (tree.symm ▸ u) ie je ne with ⟨p,h⟩|⟨p,h⟩
  · have nr : i ≠ b.root := fun k => by rw [k,b.low] at h; omega
    have nx : i ≠ x := by intro k; have := lo j hj; rw [k] at h; omega
    exact ⟨p ▸ b.stepUp a nx,fun z t v => c z (.child nr (p.symm ▸ t)) v⟩
  · have nr : j ≠ b.root := fun k => by rw [k,b.low] at h; omega
    refine ⟨.child nr (p.symm ▸ a),?_⟩
    intro z t v
    by_cases e : j = z
    · exact e ▸ hj
    exact c z (p ▸ b.stepUp t e) v

theorem helly [Finite W] (tree : b.used = U) {F : Set (Set W)}
    (family : Family (graph edge U) univ F) : ∃ x, ∀ X ∈ F, x ∈ X := by
  by_cases ne : F.Nonempty
  · let heads := {x | ∃ X ∈ F, x ∈ X ∧ ∀ y ∈ X, b.h x ≤ b.h y}
    have minAt : ∀ X ∈ F, ∃ x ∈ X, ∀ y ∈ X, b.h x ≤ b.h y := by
      intro X a
      obtain ⟨y,h,_⟩ := family.2 _ a _ a
      exact exists_min_image X b.h (toFinite _) ⟨y,h⟩
    have nh : heads.Nonempty := by
      obtain ⟨X,a⟩ := ne
      obtain ⟨x,h,g⟩ := minAt _ a
      exact ⟨x,X,a,h,g⟩
    obtain ⟨x,⟨X,hx,ax,lx⟩,high⟩ := exists_max_image heads b.h (toFinite _) nh
    refine ⟨x,?_⟩
    intro Y hy
    obtain ⟨y,ay,ly⟩ := minAt _ hy
    obtain ⟨z,zx,zy⟩ := family.2 X hx Y hy
    exact (b.initial tree (family.1 _ hy).2 ay ly zy).2 x
      (b.initial tree (family.1 _ hx).2 ax lx zx).1 (high y ⟨Y,hy,ay,ly⟩)
  exact ⟨b.root,fun X a => False.elim (ne ⟨X,a⟩)⟩

end Breadth
end Lax420267Proofs.Structural
end

/- Dual -/
section
open Lax420267.Graphs Lax420267.Sphere Lax420267Proofs.Transversal
open Set
namespace Lax420267Proofs.Structural
variable {W E F : Type} {x y z : W} {edge : E → Set W} {U : Set E}

variable [Finite W] [Finite E] [Finite F] (T : Triangulation W E F)
    (b : Breadth T.edge univ)

def shadow (x : W) := {i | ∃ y ∈ T.face i, b.Anc x y}
def cotree := graph (dual T.edge T.face) b.usedᶜ

theorem starShadow {i : F} (h : x ∈ T.face i) : i ∈ shadow T b x := ⟨x,h,.self⟩

theorem shadowSub (nr : y ≠ b.root) (py : b.p y = x) : shadow T b y ⊆ shadow T b x := by
  rintro i ⟨z,a,d⟩
  refine ⟨z,a,?_⟩
  clear a
  induction d with
  | self => exact .child nr (py.symm ▸ Breadth.Anc.self)
  | child n _ ih => exact .child n ih

theorem edgeFace (e : E) : ∃ i, T.edge e ⊆ T.face i := by
  obtain ⟨i,h⟩ := (ncard_pos).mp (show 0 < (dual T.edge T.face e).ncard by rw [T.two]; decide)
  exact ⟨i,h⟩

/-- Around a primal vertex omit the edge to its parent. Replace each missing
dual step across a child edge by a walk through the shadow of the child. -/
theorem starLinks (x : W)
    (ih : ∀ y, b.h x < b.h y → ConnectedIn (cotree T b) (shadow T b y))
    {i j : F} (a : x ∈ T.face i) (c : x ∈ T.face j) :
    Link (cotree T b) (shadow T b x) i j := by
  let O := {e | x ≠ b.root ∧ e = b.pick x}
  have os : O.ncard ≤ 1 := (ncard_le_one).mpr fun _ e _ f => e.2.trans f.2.symm
  have h := T.around x O os i a j c
  apply h.2.2 (fun t => Link (cotree T b) (shadow T b x) i t)
    (reflL _ (starShadow T b a))
  rintro u hu v hv ⟨ne,e,⟨xe,eo⟩,eu,ev⟩ now
  apply transL now
  by_cases used : e ∈ b.used
  · obtain ⟨y,hy,rfl⟩ := used
    have pair := (b.tree y hy.2).2
    rw [pair] at xe
    have p : b.p y = x := by
      rcases xe with h|h
      · subst x; exact False.elim (eo ⟨hy.2,rfl⟩)
      exact Eq.symm h
    have high := b.down y hy.2
    rw [p] at high
    have ye : y ∈ T.edge (b.pick y) := by rw [pair]; exact mem_insert _ _
    exact monoL (ih y (by omega) _ (starShadow T b (eu ye)) _
      (starShadow T b (ev ye))) (shadowSub T b hy.2 p)
  · exact edgeL (starShadow T b hu) (starShadow T b hv) ⟨ne,e,used,eu,ev⟩

theorem shadowConn (x : W) : ConnectedIn (cotree T b) (shadow T b x) := by
  classical
  by_contra hn
  let bad := {y | ¬ConnectedIn (cotree T b) (shadow T b y)}
  obtain ⟨y,hy,mx⟩ := exists_max_image bad b.h (toFinite _) ⟨x,hn⟩
  have ih : ∀ z, b.h y < b.h z → ConnectedIn (cotree T b) (shadow T b z) :=
    fun z h => by by_contra k; exact Nat.not_le_of_lt h (mx z k)
  obtain ⟨s,hs⟩ := T.incident y
  have all : ∀ z, b.Anc y z → ∀ i, z ∈ T.face i → Link (cotree T b) (shadow T b y) s i := by
    intro z anc
    induction anc with
    | self => exact fun _ a => starLinks T b y ih hs a
    | @child z nr anc prev =>
      intro i zi
      obtain ⟨j,hj⟩ := edgeFace T (b.pick z)
      rw [(b.tree z nr).2] at hj
      have jz : z ∈ T.face j := hj (mem_insert _ _)
      have jp : b.p z ∈ T.face j := hj (mem_insert_of_mem _ rfl)
      have high := b.down z nr
      have := b.upper anc
      have sub : shadow T b z ⊆ shadow T b y := by
        rintro t ⟨v,a,g⟩
        refine ⟨v,a,?_⟩
        clear a
        induction g with
        | self => exact .child nr anc
        | child n _ step => exact .child n step
      exact transL (prev j jp) (monoL (ih z (by omega) j (starShadow T b jz)
        i (starShadow T b zi)) sub)
  apply hy
  rintro i ⟨u,a,c⟩ j ⟨v,d,e⟩
  exact transL (symL (all u c i a)) (all v e j d)

theorem cotreeCon : ConnectedIn (cotree T b) univ := by
  have eq : shadow T b b.root = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨x,a⟩ := (ncard_pos).mp (show 0 < (T.face i).ncard by rw [T.triples]; decide)
    exact ⟨x,a,b.rootAnc x⟩
  rw [← eq]
  exact shadowConn T b _

theorem cotreeHelly {H : Set (Set F)} (fam : Family (cotree T b) univ H) :
    ∃ i, ∀ X ∈ H, i ∈ X := by
  obtain ⟨x⟩ := T.vertex
  obtain ⟨i,a⟩ := T.incident x
  obtain ⟨y,z,w,ne,_,_,eq⟩ := ncard_eq_three.mp (T.triples i)
  obtain ⟨e,_⟩ := T.sides i y z (by rw [eq]; simp) (by rw [eq]; simp) ne
  let inst : Nonempty E := ⟨e⟩
  obtain ⟨c⟩ := breadth i T.two (cotreeCon T b)
  have size := ncard_add_ncard_compl b.used
  have := b.size
  have := c.size
  have := T.euler
  have tree : c.used = b.usedᶜ := eq_of_subset_of_ncard_le c.sub (by omega)
  exact c.helly tree fam

end Lax420267Proofs.Structural
end

/- Counting -/
section
open Lax420267.Graphs
namespace Lax420267Proofs.Structural
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Lax420267Proofs.Geometry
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

end Lax420267Proofs.Structural
end

/- Strips -/
section
open Lax420267.Graphs
namespace Lax420267Proofs.Structural
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Set
variable {S C T : Set V} {k Δ b w D : ℕ} {d : V → ℕ}

open Lax420267Proofs.Separators
variable [Finite V] {U L R : Set V} {e : V → ℕ}

open Lax420267Proofs.Transversal

open Lax420267Proofs.Geometry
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

end Lax420267Proofs.Structural
end

/- Spherical -/
section
open Lax420267.Graphs Lax420267.Sphere Lax420267Proofs.Transversal
open Set
namespace Lax420267Proofs.Structural
variable {W E F : Type} {x y z : W} {edge : E → Set W} {U : Set E}

variable [Finite W] [Finite E] [Finite F] (T : Triangulation W E F)
    (b : Breadth T.edge univ)

variable {V : Type} {G : SimpleGraph V} (ι : V → W)
    (emb : ∀ x y, G.Adj x y → (graph T.edge univ).Adj (ι x) (ι y))

def traceFaces (X : Set V) := {i | ∃ x ∈ X, i ∈ shadow T b (ι x)}

include emb in
theorem traceConn {X : Set V} (con : ConnectedIn G X) :
    ConnectedIn (cotree T b) (traceFaces T b ι X) := by
  let A := traceFaces T b ι X
  have sm : ∀ x ∈ X, shadow T b (ι x) ⊆ A := fun x a _ h => ⟨x,a,h⟩
  rintro i ⟨x,hx,xi⟩ j ⟨y,hy,yj⟩
  have link : ∀ u ∈ X, ∀ k ∈ shadow T b (ι u), Link (cotree T b) A i k := by
    intro u hu
    apply (con _ hx _ hu).2.2 (fun t => ∀ k ∈ shadow T b (ι t), Link (cotree T b) A i k)
    · exact fun _ a => monoL (shadowConn T b _ _ xi _ a) (sm x hx)
    intro l _ m hm adj il k km
    obtain ⟨_,e,_,a,c⟩ := emb l m adj
    obtain ⟨o,h⟩ := edgeFace T e
    exact transL (il o (starShadow T b (h a))) (monoL
      (shadowConn T b _ _ (starShadow T b (h c)) _ km) (sm m hm))
  exact link _ hy _ yj

include emb in
theorem triangulated [Finite V] (inj : Function.Injective ι) :
    Layered G (b.h ∘ ι) 3 := by
  refine ⟨fun {x y} e => b.slow (emb x y e),?_⟩
  intro H fam
  have fam' : Family (cotree T b) univ (traceFaces T b ι '' H) := by
    constructor
    · rintro _ ⟨X,hx,rfl⟩
      exact ⟨subset_univ _,traceConn T b ι emb (fam.1 X hx).2⟩
    · rintro _ ⟨X,hx,rfl⟩ _ ⟨Y,hy,rfl⟩
      obtain ⟨x,a,c⟩ := fam.2 X hx Y hy
      obtain ⟨i,i'⟩ := T.incident (ι x)
      exact ⟨i,⟨x,a,starShadow T b i'⟩,x,c,starShadow T b i'⟩
  obtain ⟨i,cap⟩ := cotreeHelly T b fam'
  refine ⟨{x | i ∈ shadow T b (ι x)},?_,?_⟩
  · intro j
    let P := fun u => {x | b.Anc (ι x) u ∧ b.h (ι x) = j}
    have small : ∀ u ∈ T.face i, (P u).ncard ≤ 1 := by
      intro u _
      exact (ncard_le_one).mpr fun _ a _ c => inj (b.common a.1 c.1 (a.2.trans c.2.symm))
    apply le_trans _ (show (T.face i).ncard * 1 ≤ 3 by rw [T.triples])
    apply coverSize _ P small
    rintro x ⟨⟨y,hy,anc⟩,eq⟩
    exact ⟨y,hy,anc,eq⟩
  · intro X h
    obtain ⟨x,hx,a⟩ := cap _ (mem_image_of_mem _ h)
    exact ⟨x,hx,a⟩

/--
Take a breadth-first tree. Its complementary edges form a dual tree by
connectivity of the incident face cycles and Euler's formula. The faces of
the descendant subtrees give connected sets in the dual tree. A common
face contributes at most one ancestor per corner in each layer.
-/
theorem layeredThree {V : Type} [Finite V] {G : SimpleGraph V}
    (plane : Planar G) : ∃ f, Layered G f 3 := by
  obtain ⟨W,E,F,_,_,_,T,ι,inj,emb⟩ := plane
  obtain ⟨x⟩ := T.vertex
  obtain ⟨i,_⟩ := T.incident x
  obtain ⟨y,z,_,ne,_,_,eq⟩ := ncard_eq_three.mp (T.triples i)
  obtain ⟨e,_⟩ := T.sides i y z (by rw [eq]; simp) (by rw [eq]; simp) ne
  let inst : Nonempty E := ⟨e⟩
  obtain ⟨b⟩ := breadth x T.pairs T.connected
  exact ⟨_,triangulated T b ι emb inj⟩

end Lax420267Proofs.Structural
end

/- Main -/
section
namespace Lax420267Proofs.Structural
open Lax420267 Lax420267.Graphs Lax420267Proofs.Transversal
open Set

theorem isolated {V : Type} [Finite V] {G : SimpleGraph V} (deg : DegreeAtMost G 0) :
    HasBlocking G 6 1 := by
  refine ⟨fun x => {x},?_,?_⟩
  · intro x _
    refine ⟨rfl,subset_univ _,by simp,?_,?_⟩
    · rintro a rfl b rfl; exact reflL G rfl
    · rintro y rfl; rfl
  · intro v l u st _ _
    by_contra hn
    have h := st l le_rfl (by omega)
    have z := deg (v l)
    have : 0 < {y | G.Adj (v l) y}.ncard := (ncard_pos).mpr ⟨_,h⟩
    omega

end Lax420267Proofs.Structural
end

/- MathlibPaths -/
section
open Lax420267.Graphs
namespace Lax420267Proofs.Structural
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Set Lax420267

theorem inducedLink (a : (G.induce A).Connected) : ConnectedIn G A := by
  intro x hx y hy
  obtain ⟨p⟩ := a.preconnected ⟨x,hx⟩ ⟨y,hy⟩
  let f := fun i => (p.getVert i).val
  have st : Steps G f 0 p.length := fun i _ h => p.adj_getVert_succ h
  have h := walkL st (show Inside A f 0 p.length from
    fun i _ _ => (p.getVert i).property) (Nat.zero_le _)
  simpa only [f,p.getVert_zero,p.getVert_length] using h

theorem linkInduced (con : ConnectedIn G A) (a : x ∈ A) : (G.induce A).Connected := by
  let inst : Nonempty A := ⟨⟨x,a⟩⟩
  apply SimpleGraph.Connected.mk
  intro u v
  have h := con u u.property v v.property
  have q : ∀ hv : v.val ∈ A, (G.induce A).Reachable u ⟨v.val,hv⟩ := by
    apply h.2.2 (fun t => ∀ h : t ∈ A, (G.induce A).Reachable u ⟨t,h⟩)
    · exact fun _ => SimpleGraph.Reachable.refl _
    · intro i ai j aj e hh _
      exact (hh ai).trans (SimpleGraph.Adj.reachable (G := G.induce A)
        (show (G.induce A).Adj ⟨i,ai⟩ ⟨j,aj⟩ from e))
  exact q v.property

end Lax420267Proofs.Structural
end

/- Decomposition -/
section
open Lax420267.Graphs
namespace Lax420267Proofs.Structural
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Lax420267 Lax420267Proofs.Transversal Lax420267.Sphere Set

def ends (G : SimpleGraph V) (e : G.edgeSet) : Set V := {x | x ∈ e.val}

theorem sizeEnds (G : SimpleGraph V) (e : G.edgeSet) : (ends G e).ncard = 2 := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h := (G.mem_edgeSet).mp he
    have eq : ends G ⟨s(x,y),he⟩ = {x,y} := by
      ext z; exact Sym2.mem_iff
    rw [eq,ncard_pair h.ne]

theorem rebuild (G : SimpleGraph V) : graph (ends G) univ = G := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  constructor
  · rintro ⟨ne,⟨e,he⟩,_,a,b⟩
    change x ∈ e at a
    change y ∈ e at b
    induction e using Sym2.inductionOn with
    | _ i j =>
      have h := (G.mem_edgeSet).mp he
      rcases Sym2.mem_iff.mp a with rfl|rfl <;>
        rcases Sym2.mem_iff.mp b with rfl|rfl <;> first | exact h | exact h.symm | contradiction
  · intro h
    exact ⟨h.ne,⟨s(x,y),(G.mem_edgeSet).mpr h⟩,trivial,Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _⟩

theorem treeHelly [Finite V] (tree : G.IsTree) {H : Set (Set V)} (fam : Family G univ H) :
    ∃ x, ∀ X ∈ H, x ∈ X := by
  obtain ⟨r⟩ := tree.connected.nonempty
  have con : ConnectedIn G univ := by
    intro x _ y _
    obtain ⟨p⟩ := tree.connected.preconnected x y
    have st : Steps G p.getVert 0 p.length := fun i _ h => p.adj_getVert_succ h
    have h := walkL st (show Inside univ p.getVert 0 p.length from
      fun _ _ _ => trivial) (Nat.zero_le _)
    simpa only [p.getVert_zero,p.getVert_length] using h
  by_cases ne : Nonempty G.edgeSet
  · have c : ConnectedIn (graph (ends G) univ) univ := by rwa [rebuild]
    obtain ⟨b⟩ := breadth r (sizeEnds G) c
    have sz := (SimpleGraph.isTree_iff_connected_and_card.mp tree).2
    have := b.size
    have t : b.used = univ := eq_of_subset_of_ncard_le (subset_univ _)
      (by rw [ncard_univ]; omega)
    exact b.helly t (by rwa [rebuild])
  · refine ⟨r,?_⟩
    intro X a
    obtain ⟨x,h,_⟩ := fam.2 X a X a
    exact (con _ trivial x trivial).2.2 (fun t => t ∈ X → r ∈ X) id
      (fun i _ j _ e => False.elim (ne ⟨⟨s(i,j),(G.mem_edgeSet).mpr e⟩⟩)) h

def occurs {I : Type} (B : I → Set V) (X : Set V) := {i | ∃ x ∈ X, x ∈ B i}

theorem fromBags {I : Type} [Finite I] {T : SimpleGraph I} {B : I → Set V}
    {f : V → ℕ} {k : ℕ} (lay : Layering G f) (tree : T.IsTree)
    (fib : ∀ x, (T.induce {i | x ∈ B i}).Connected)
    (edge : ∀ x y, G.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i)
    (sz : ∀ i j, {x | x ∈ B i ∧ f x = j}.ncard ≤ k) : Layered G f k := by
  refine ⟨lay,?_⟩
  intro H fam
  have h : Family T univ (occurs B '' H) := by
    constructor
    · rintro _ ⟨X,hx,rfl⟩
      refine ⟨subset_univ _,?_⟩
      rintro i ⟨u,ux,ui⟩ j ⟨w,wx,wj⟩
      have sm : ∀ x ∈ X, {s | x ∈ B s} ⊆ occurs B X := fun x a _ c => ⟨x,a,c⟩
      have go : ∀ t, w ∈ B t → Link T (occurs B X) i t := by
        apply ((fam.1 X hx).2 u ux w wx).2.2
          (fun y => ∀ t, y ∈ B t → Link T (occurs B X) i t)
        · exact fun t a => monoL (inducedLink (fib u) i ui t a) (sm u ux)
        intro x _ y hy e p t a
        obtain ⟨s,c,d⟩ := edge _ _ e
        exact transL (p _ c) (monoL (inducedLink (fib y) s d t a) (sm y hy))
      exact go j wj
    · rintro _ ⟨X,hx,rfl⟩ _ ⟨Y,hy,rfl⟩
      obtain ⟨x,a,c⟩ := fam.2 X hx Y hy
      obtain ⟨⟨i,hi⟩⟩ := (fib x).nonempty
      exact ⟨i,⟨x,a,hi⟩,x,c,hi⟩
  obtain ⟨i,hit⟩ := treeHelly tree h
  refine ⟨B i,sz i,?_⟩
  intro X hx
  obtain ⟨x,a,c⟩ := hit _ (mem_image_of_mem _ hx)
  exact ⟨x,a,c⟩

end Lax420267Proofs.Structural
end
