import ColmezArithmetic.SeesawPairOrientation
import ColmezArithmetic.TerminalPoles

/-!
# A coordinate test for the terminal neighbor classes

The residue is read uniquely from the second marked row. The first
marked row has the prescribed pole automatically when their linear
combination is integral. All other entries are integral.
-/
noncomputable section
open New New.Space New.Weil New.stdLattice New.IsSplitLevel NumberField Matrix
open scoped Classical
namespace Colmez.Seesaw

variable {E I J K : Type} [Field E] [CMType E] {S : Finset (FinPlace E)}
    {N : ℕ} [Fact N.Prime] [hS : IsSplitLevel S N]

local notation "e" => idem (S : Set (FinPlace E))

theorem pole_cleared (y : S → ZMod N) : (N : 𝔸f E) * residueOverN y ∈ Ô E := by
  obtain ⟨_,h⟩ := hS.terminal_residue_exists (residueOverN y)
  have hx := ((h y).mp (by simp)).1
  rwa [mul_left_comm,idem_mul_residueOverN] at hx

theorem pole_choice (v : 𝔸f E) (hi : (1-star e)*v ∈ Ô E) (hp : e * (N * star v) ∈ Ô E) :
    ∃! y : S → ZMod N, v - -star (residueOverN y) ∈ Ô E := by
  obtain ⟨b,hb⟩ := hS.terminal_residue_exists (-star v)
  have hm : e * ((N : 𝔸f E) * -star v) ∈ Ô E := by simpa using neg_mem hp
  refine ⟨b,?_,fun y hy ↦ ((hb y).mp ?_).2.symm⟩
  · have hb' := neg_mem (star_mem_Ô ((hb b).mpr ⟨hm,rfl⟩))
    have hstar : star e * star (residueOverN b) = star (residueOverN b) := by
      rw [← star_mul',idem_mul_residueOverN]
    rw [star_mul',star_sub,star_neg,star_star,mul_sub,hstar] at hb'
    convert add_mem hi hb' using 1
    ring
  · have he : e * (-star v - residueOverN y) = -(e * star (v - -star (residueOverN y))) := by
      rw [star_sub,star_neg,star_star]
      ring
    rw [he]
    exact neg_mem (mul_mem (idem_mem_Ô _) (star_mem_Ô hy))

variable [WeilData E] [DecidableEq I] [DecidableEq K] (a : I) (b : K)
local notation "η" => (normNegOne (E := E) : 𝔸f E)

def polePair (y : J → S → ZMod N) : PairCells I J K → 𝔸f E :=
  fun q ↦ Sum.elim (fun i ↦ if i = a then η * star (residueOverN (y q.2)) else 0)
    (fun k ↦ if k = b then -star (residueOverN (y q.2)) else 0) q.1

structure PoleBounds (S : Finset (FinPlace E)) (N : ℕ) (v : PairCells I J K → 𝔸f E) : Prop where
  left : ∀ i ≠ a, ∀ j, v (.inl i,j) ∈ Ô E
  right : ∀ k ≠ b, ∀ j, v (.inr k,j) ∈ Ô E
  link : ∀ j, v (.inl a,j) + η * v (.inr b,j) ∈ Ô E
  off : ∀ j, (1-star (idem (S : Set (FinPlace E)))) * v (.inr b,j) ∈ Ô E
  pole : ∀ j, idem (S : Set (FinPlace E)) * (N * star (v (.inr b,j))) ∈ Ô E

theorem polePair_unique {v : PairCells I J K → 𝔸f E} (h : PoleBounds a b S N v) :
    ∃! y : J → S → ZMod N, v - polePair a b y ∈ stdLattice E _ := by
  choose y hy using fun j ↦ (pole_choice (N := N) (S := S) (v (.inr b,j)) (h.off j) (h.pole j)).exists
  refine ⟨y,?_,fun z hz ↦ ?_⟩
  · rintro ⟨i|k,j⟩
    · by_cases hi : i = a
      · subst i
        have hm := sub_mem (h.link j) (mul_mem (show η ∈ Ô E from normNegOne.val.prop) (hy j))
        simp only [Pi.sub_apply,polePair,Sum.elim_inl,ite_true]
        convert hm using 1
        ring
      · simpa [polePair,hi] using h.left i hi j
    · by_cases hk : k = b
      · subst k
        simpa [polePair] using hy j
      · simpa [polePair,hk] using h.right k hk j
  · funext j
    exact (pole_choice (N := N) (S := S) (v (.inr b,j)) (h.off j) (h.pole j)).unique
      (by simpa [polePair] using hz (.inr b,j)) (hy j)

end Colmez.Seesaw
