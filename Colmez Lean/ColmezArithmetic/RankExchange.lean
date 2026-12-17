import ColmezArithmetic.RankSquare
import ColmezArithmetic.SeparationAuxiliary
import New.Determinant.Exchange.OneSquare

/-!
# Arithmetic exchange for the auxiliary characters

Specialize the Axiom Math four-space identity to the two characters
on a square of the marked-period triangle. Evenness and compatibility
follow from the dimensions, and tameness from the large local orders.
The result is an equality of vectors for every descent datum, with
a scalar independent of both that datum and the input form.
-/

noncomputable section

open New New.Space New.Exchange NumberField Matrix Fintype

namespace Colmez.RankChain

variable {E : Type} [Field E] [CMType E] [WeilData E]
    {𝔪 : Modulus E} {M : ℕ} (z : Auxiliary 𝔪 M) (o H : ℕ)

abbrev plusChar (j : ℕ) (r : Type) [Fintype r] : AutChar E := z.left o H j (card r)

abbrev minusChar (j : ℕ) (r : Type) [Fintype r] : AutChar E := z.right o H j (card r)

variable {n m r : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype r] [DecidableEq r] {s : n → ℤˣ} {u : m → ℤˣ} {t : m ⊕ r → ℤˣ} {v : n ⊕ r → ℤˣ}
    (S : Space E n s) (U : Space E m u) (T : Space E (m ⊕ r) t) (V : Space E (n ⊕ r) v)
    {kS : Bool → GInf E s → ℂ} {kT : Bool → GInf E t → ℂ}
    {kU : Bool → GInf E u → ℂ} {kV : Bool → GInf E v → ℂ}
    {P : MvPolynomial (InfinitePlace E × (m ⊕ r) × m) ℂ}
    {Q : MvPolynomial (InfinitePlace E × (m ⊕ r) × (n ⊕ r)) ℂ}
    {P' : MvPolynomial (InfinitePlace E × (n ⊕ r) × n) ℂ}
    {Q' : MvPolynomial (InfinitePlace E × m × n) ℂ}

/-- The one-square identity at indices `h + δ` and `h`. -/
theorem arithmetic_exchange (h δ : ℕ) (hδ : 0 < δ) (hM : δ ≤ 8 * M)
    (hcard : card m = card n + card r)
    (hsign : negCount (u ⊕ᵥ v) = negCount t + negCount s)
    (hfew : 2 * negCount (u ⊕ᵥ v) + 2 ≤ card (m ⊕ n ⊕ r))
    (hlarge : card m ≤ δ * (2 * H))
    (hP : IsEdgeFamily (fun _ : Unit ↦ plusChar z o H (h+δ)) kU kT false P)
    (hQ : IsEdgeFamily (fun _ : Unit ↦ minusChar z o H h) kV kT true Q)
    (hP' : IsEdgeFamily (fun _ : Unit ↦ plusChar z o H (h+δ)) kS kV false P')
    (hQ' : IsEdgeFamily (fun _ : Unit ↦ minusChar z o H h) kS kU true Q') :
    ∃ c : ℂ, ∀ (p : Matrix m n 𝔪.ResidueRing → ℂ) (x : U.Form (kU false)),
    (card (GL n 𝔪.ResidueRing) : ℂ) • modLift S V (plusChar z o H (h+δ)) P'
        (pointDatum 𝔪.ResidueRing) (kS false) (kV false)
        (modTransposedLift S U (minusChar z o H h) Q' p (kU false) (kS false) x) =
      (c * card (GL (m ⊕ r) 𝔪.ResidueRing) : ℂ) •
        modTransposedLift V T (minusChar z o H h) Q (nextDatum p) (kT false) (kV false)
          (modLift U T (plusChar z o H (h+δ)) P (pointDatum 𝔪.ResidueRing)
            (kU false) (kT false) x) := by
  have hev : Even (card m + card (n ⊕ r)) := by
    rw [card_sum, ← hcard]
    exact ⟨card m, rfl⟩
  obtain ⟨_, κ, hlaw⟩ := one_square_identity_of_isEdgeFamily S T U V
    (d := true) (a := fun _ : Unit ↦ plusChar z o H (h+δ))
    (b := fun _ ↦ minusChar z o H h) (ν := fun _ ↦ z.ratio o H (h+δ) h)
    (𝔪 := fun _ ↦ 𝔪) (χ := fun _ ↦ 𝔪.charOfTamePart (z.ψ ^ δ)⁻¹)
    (μ := fun _ ↦ (↑(δ * (2 * H)) : ℤ))
    hQ hP hP' hQ' swapFirstTwo hsign (card r) (by rw [card_sum]; omega) hfew
    (fun _ ↦ by simp only [card_sum]; omega) (fun _ ↦ z.tame_ratio o H h hδ hM)
    (fun _ {_ _} _ _ he ↦ z.rank_compatible o H (h+δ) h _ _ m (n ⊕ r) he hev)
  obtain ⟨c, _, _, hc⟩ := hlaw ()
  exact ⟨κ / c, square_sum_on_forms S U 𝔪 (plusChar z o H (h+δ)) (minusChar z o H h)
    T V (kS false) (kT false) (kU false) (kV false) P Q P' Q'
    (χ := 𝔪.charOfTamePart (z.ψ ^ δ)⁻¹) hc⟩

end Colmez.RankChain
