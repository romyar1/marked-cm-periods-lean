import ColmezArithmetic.RankAnalyticRow

/-!
# The finite unfolding identity for a filled triangle

All arrow, transpose and principal invariance requirements follow
from the parameter correspondences and the actual residue vector.
-/
noncomputable section
open New New.Space New.Grading NumberField MeasureTheory
open scoped Classical InnerProductSpace
open Colmez.Seesaw
namespace Colmez.RankChain.Triangle

variable {E B T : Type} [Field E] [CMType E] [WeilData E]
    [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
    (D : Triangle E B T) {𝔪 : Modulus E} {m : ℕ}
    (F : D.Filling m) (z : Auxiliary 𝔪 (m+1)) (o H : ℕ)
    {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [Nonempty B]

local notation "R" => D.analyticRow F z o H
local notation "K" => J B T 𝔪

set_option maxHeartbeats 900000 in
theorem filled_cut (hm : D.Matches o H (m+1))
    (Ω : ∀ i, Finset (Gf E (Column B T i) ⧸ K i))
    (hΩ : ∀ i, ∀ g : Gf E (Column B T i), (g : Gf E (Column B T i) ⧸ K i) ∈ Ω i ↔
      g ∈ stdLevel E (Column B T i))
    {X : Type} [Fintype X] [DecidableEq X]
    (Ytop : Grading (D.space 0 (m+1)) F.N X (m - (m+1)))
    (A : (∀ i, GInf E ((R).signs i)) → ℂ) (ξ₀ : ∀ i, GInf E ((R).signs i))
    (P : Submodule ℂ U) (L : U →ₗ[ℂ] D.Forms 0 0)
    (src : U → (F.grading 0 (Nat.zero_le _)).besselGroup → ℂ)
    (hw : ∀ φ, (F.grading 0 (Nat.zero_le _)).IsEquivariant (src φ))
    (hs : ∀ φ ∈ P, (withSource R (src φ)).Bounded)
    (d : (∀ i, Gf E (Column B T i) ⧸ K i) → V)
    (ev : V →ₗ[ℂ] U →ₗ[ℂ] D.Forms 0 (m+1))
    (hzero : ∀ φ ∈ P, ∀ w : (D.space 0 0).Form (star (D.kernel 0)), HasLevel w (K 0) →
      (∫ g, w g * L φ g ∂(D.space 0 0).quotMeasure) =
        rowPeriod (withSource R (src φ)) ξ₀ 1 0 (Nat.zero_le _) w)
    (htop : ∀ ξ y φ (w : D.Forms 0 (m+1)),
      (∫ g, (withSource R (src φ)).unfoldStage ξ y m le_rfl Ytop g *
        star (w g) ∂Ytop.ratBessel.quotMeasure) = A ξ * ⟪w, ev (d (rowClasses R K y)) φ⟫_ℂ) :
    ∃ c : ℂ, ∀ φ ∈ P,
      forwardForms (R).space (R).char (R).datum (fun i ↦ stdLevelIndex (K i)) D.kernel
        (L φ) (m+1) =
      c • ev (cutSum Ω d (List.range' 1 m) (rowClasses R K 1)) φ := by
  obtain ⟨hu,hd⟩ := D.arrows F z o H hm
  let hK : ∀ i, IsLevel (K i) := fun i ↦ inferInstanceAs
    (IsLevel (𝔪.levelOfSubgroup ⊥ : Subgroup (Gf E (Column B T i))))
  exact @form_cut_identity E _ _ _ R K hK Ω U V _ _ _ _ (fun i _ _ ↦ hΩ i) X _ _ Ytop A ξ₀ 1 (one_mem _)
    D.kernel hu hd (D.datum_invariant F z o H 0) P L src hw hs d ev hzero htop

end Colmez.RankChain.Triangle
