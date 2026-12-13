import Lax278242Proofs.Spherical

namespace Lax278242Proofs
open Lax278242 Lax278242.Graphs Lax278242.Transversal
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

end Lax278242Proofs
