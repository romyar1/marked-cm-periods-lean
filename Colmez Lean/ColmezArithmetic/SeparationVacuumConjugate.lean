import ColmezArithmetic.SeparationVacuumTate
import ColmezArithmetic.SeparationVacuumAscent

/-!
# Galois transport on every matrix space from a rank-one germ

The remaining Taylor identity concerns the normalized section in
one complex line at each infinite place. The conjugate Weil datum,
the permutation of places and the finite coordinate map are fixed
by the given Tate data.
-/

noncomputable section
open New New.Space New.stdLattice NumberField
open scoped Classical
namespace Colmez.Vacuum.Tate
variable {E : Type} [Field E] [CMType E] [W : WeilData E] {σ : ℂ ≃+* ℂ}
    (T : Tate E σ) (h : UnitCertificate E)

def Germ (s t : InfinitePlace E → ℂ) (c₀ c : ℂ) : Prop :=
  let _ := T.weil h
  ∀ z : 𝔸f E, IsJetConjugateToPi (σ : ℂ →+* ℂ) (places E σ) s
    (t ∘ (places E σ).symm) (primitive E c₀ z) (primitive (Fibre E σ) c z)

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {s t : InfinitePlace E → ℂ} {c₀ c : ℂ}

theorem transport (hc₀ : c₀ ≠ 0) (hg : T.Germ h s t c₀ c)
    (V : Space E n ε) [V.IsStd] :
    let _ := T.weil h
    ∀ (V' : Space (Fibre E σ) n ε) [V'.IsStd],
      ∃ L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V',
        V.ScalesTranslationsTo V' (σ : ℂ →+* ℂ) (AddMonoidHom.id _) L ∧
        L (c₀ ^ Fintype.card n • V.vacElem) = c ^ Fintype.card n • V'.vacElem ∧
        ∀ x : n → 𝔸f E, IsJetConjugateToPi (σ : ℂ →+* ℂ) (places E σ) s
          (t ∘ (places E σ).symm) (V.finHeisenbergOp x V.vacElem)
          (L (V.finHeisenbergOp x V.vacElem)) := by
  intro W' V' hV'
  have hp : Pairing (CMType.conjBy (E := E) σ).toPlaceEmbedding σ := T.pairing
  have hs := phases _ σ hp (t := T.t) rfl T.d T.congruent n
  exact of_primitive_translates V V' hs (pow_ne_zero _ hc₀)
    (product_jets V V' (β := AddMonoidHom.id _) hg)

end Colmez.Vacuum.Tate
