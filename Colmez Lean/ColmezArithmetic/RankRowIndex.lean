import ColmezArithmetic.RankRowStabilizer
import Lib.General.Groups.IndexOfProduct
import New.Spanning.Unfolding.Climbing

/-!
# The relative index at the chosen terminal prime

At a place of the chosen half, the possible distinguished rows are
all nonzero vectors over the field with N elements. The conditions
are independent at distinct places in the half.
-/

noncomputable section
open New NumberField Matrix
open scoped Classical
namespace Colmez.RankFilling
open RankScalar

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    {z : 𝓞 E} (hs : SplitsCompletely E S.N) (hz : z * star z = S.N)
    (hπ : S.piN = terminalIdele S.N_prime hz)

include hs hz hπ

theorem row_index :
    (S.latticeStabilizer.comap S.inclHFin).relIndex (stdLevel E 𝔰.κ) =
      (S.N ^ 𝔰.k - 1 : ℕ) ^ Fintype.card (InfinitePlace E) := by
  let T := places S.N z
  let H (w : ↥T) := rowGroup 𝔰.k₀ (ResField w.val)
  have ha : IsConjApart (fun w : ↥T ↦ w.val) := by
    refine ⟨Subtype.val_injective, fun i j he ↦ ?_⟩
    exact star_away S.N_prime hs hz i.prop (he ▸ (places_iff S.N_prime hz).mp j.prop)
  have he : S.latticeStabilizer.comap S.inclHFin =
      levelOf (fun w : ↥T ↦ w.val) (Subgroup.pi Set.univ H) := by
    ext x
    rw [Subgroup.mem_comap, mem_levelOf, S.inclHFin_mem_latticeStabilizer_iff, hπ]
    change (x.1 ∈ intGL 𝔰.κ (Ô E) ∧ ∀ (_ : Unit) (j : 𝔰.κ),
      (x.1.1 - 1) 𝔰.k₀ j ∈ Ô E ∙ (terminalIdele S.N_prime hz).val) ↔ _
    refine exists_prop.symm.trans (exists_congr fun hx : x.1 ∈ intGL 𝔰.κ (Ô E) ↦ ?_)
    rw [terminal_row 𝔰.k₀ S.N_prime hs hz x hx]
    exact ⟨fun h w _ ↦ h w, fun h w ↦ h w trivial⟩
  have hi (w : ↥T) : (H w).index = S.N ^ 𝔰.k - 1 := by
    have hq : w.val.q = S.N := hs.q_eq ((mem_finPlacesAbove_iff S.N_prime).mp
      (Finset.mem_filter.mp w.prop).1)
    change (rowGroup 𝔰.k₀ (ResField w.val)).index = S.N ^ Fintype.card 𝔰.κ - 1
    rw [rowGroup_index, card_ResField, hq]
  rw [he, relIndex_levelOf (h := ha), New.Seesaw.index_pi_univ]
  simp only [hi, Finset.prod_const, Finset.card_univ, Fintype.card_coe, T,
    card_places S.N_prime hs hz]

end Colmez.RankFilling
