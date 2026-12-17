import ColmezArithmetic.RankLevels
import Lib.SiegelWeil.RallisInner.SharpData
import New.Determinant.Chain.SquareLaw

/-!
# The first lift on a principal-level space

The indication of a matrix with a left inverse gives sharp data at
principal level, with the stated exact mass. The Rallis inner product
formula proves injectivity. The final specialization uses the harmonic
polynomial for a pair of corresponding parameter lists and the point
of the first arrow of each row.
-/

noncomputable section

open New New.Space New.SiegelWeil New.Exchange New.Fock NumberField Matrix Fintype

namespace Colmez.RankChain

variable {E n m : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {s' : m → ℤˣ} (S : Space E n s) (T : Space E m s')
    (𝔪 : Modulus E) {γ γ' : InfinitePlace E → ℤ}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}

/-- Forms fixed by the principal kernel of the reduction map. -/
abbrev principalForms (e : GInf E s → ℂ) : Submodule ℂ (S.Form e) :=
  levelSpace (S.formRep e) (𝔪.levelOfSubgroup ⊥)

/-- The sharp datum and its exact mass, for any split injection over
the residue ring. -/
theorem split_indicator_sharp (b : AutChar E) [b.HasWeight γ' ψ']
    (hψ' : ∀ w ∉ 𝔪.places, ψ' w = 1) (hne : Nonempty 𝔪.places)
    (X : Matrix m n 𝔪.ResidueRing) (Y : Matrix n m 𝔪.ResidueRing) (hXY : Y * X = 1) :
    IsSharp b 𝔪.places.conjClosure (vacuumDatum S T 𝔪 (Pi.single X 1)).val
      (𝔪.levelOfSubgroup ⊥)
      (1 / card (m × n → 𝔪.ResidueRing) / card (GL n 𝔪.ResidueRing)) := by
  let F : Matrix m n 𝔪.ResidueRing → ℂ := Pi.single X 1
  have hnorm : star F ⬝ᵥ F = 1 := by simp [F]
  have hleft (x) (hx : F x ≠ 0) : Y * x = 1 := by
    have he : x = X := by simpa [F, Pi.single_apply] using hx
    exact he.symm ▸ hXY
  have h := isSharp_vacuumDatum_of_mul_eq_one (S := S) T b (.inr hne) Y hleft hψ'
    (hnorm.trans_ne one_ne_zero)
  rw [hnorm] at h
  exact h

/-- In the strict stable range, the actual lift of any sharp point
indicator is injective on principal-level forms. -/
theorem split_indicator_injective
    (a : ∀ (r : Type) [Fintype r], AutChar E) [(a n).HasWeight γ ψ] [(a m).HasWeight γ' ψ']
    (hψ' : ∀ w ∉ 𝔪.places, ψ' w = 1) (hne : Nonempty 𝔪.places)
    (X : Matrix m n 𝔪.ResidueRing) (Y : Matrix n m 𝔪.ResidueRing) (hXY : Y * X = 1)
    {e : GInf E s → ℂ} {e' : GInf E s' → ℂ}
    {P : MvPolynomial (InfinitePlace E × m × n) ℂ}
    (hedge : IsEdge (realPairWeil γ γ') e e' (polyVector (realSigns E (homSigns s s')) P))
    (hr : 2 * card n < card m) :
    Set.InjOn (modLift S T a P (Pi.single X 1) e e') (principalForms S 𝔪 e) := by
  obtain ⟨_, _, hip⟩ := rallis_inner_product_cosetTerm (S := S) (T := T) hedge hr
  have hs := split_indicator_sharp S T 𝔪 (a m) hψ' hne X Y hXY
  intro x hx y hy hxy
  have hlev : HasLevel (x - y : S.Form e).val (𝔪.levelOfSubgroup ⊥) :=
    mem_levelSpace_formRep_iff.mp ((principalForms S 𝔪 e).sub_mem hx hy)
  apply sub_eq_zero.mp
  apply (hip (a n) (a m) hs (x-y) hlev).1
  exact (map_sub (modLift S T a P (Pi.single X 1) e e') x y).trans (sub_eq_zero.mpr hxy)

variable {r : Type} [Fintype r] [DecidableEq r] {s₁ : n ⊕ r → ℤˣ} (U : Space E (n ⊕ r) s₁)

/-- At the first pair of a triangle row the forward arrow is the
point datum for the standard inclusion. Parameter correspondence
supplies the required real edge. -/
theorem first_lift_injective [Nonempty n]
    (a : ∀ (j : Type) [Fintype j], AutChar E)
    [(a n).HasWeight γ ψ] [(a (n ⊕ r)).HasWeight γ' ψ']
    (hψ' : ∀ w ∉ 𝔪.places, ψ' w = 1) (hne : Nonempty 𝔪.places)
    {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → n ⊕ r → ℤ}
    (hcor : ParamsCorrespond γ γ' l l' s s₁) (hr : 2 * card n < card (n ⊕ r)) :
    Set.InjOn (modLift S U a (jointHarmonic γ γ' l l' s s₁) (pointDatum 𝔪.ResidueRing)
      (typeKernel l s) (typeKernel l' s₁)) (principalForms S 𝔪 (typeKernel l s)) := by
  let X : Matrix (n ⊕ r) n 𝔪.ResidueRing := inclMatrix 𝔪.ResidueRing .inl
  exact split_indicator_injective S U 𝔪 a hψ' hne X Xᵀ (inclMatrix_transpose_mul_self .inl)
    hcor.isEdge_jointHarmonic hr

end Colmez.RankChain
