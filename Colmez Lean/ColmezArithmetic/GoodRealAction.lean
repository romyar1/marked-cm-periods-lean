import ColmezArithmetic.GoodSmooth
import ColmezArithmetic.GoodBiform

/-!
# Real adjunction on the bottom blocks from the actual CM eigenvalues
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open Local.Fixed Local.Good MvPowerSeries

local notation "Fr" => maximalRealSubfield a.F

def mapRealInteger (z : 𝓞 Fr) : 𝓞 s.L :=
  RingOfIntegers.mapRingHom s.realInclusion.toRingHom z

omit [IsGalois ℚ K] in
theorem mapReal_fixed (z : 𝓞 Fr) :
    (conjugation s.L).val (s.realInclusion z) = s.realInclusion z := by
  change star (algebraMap a.F s.L (z.val : a.F)) = algebraMap a.F s.L (z.val : a.F)
  rw [← map_star_CM,mem_maximalRealSubfield_iff_star_eq.mp z.val.property]

omit [IsGalois ℚ K] in
theorem mapReal_values (v : InfinitePlace s.L) (z : 𝓞 Fr) :
    s.valueAt M B p ι v (s.mapRealInteger z) = s.realEmbedding M B p ι (s.bottomBlock v) z ∧
    s.dualValueAt M B p ι v (s.mapRealInteger z) = s.realEmbedding M B p ι (s.bottomBlock v) z := by
  rw [realEmbedding,s.realLabel_restrict]
  constructor
  · rfl
  · change ((s.restricted M B p ι) ((s.label M v)
        ((conjugation s.L).val (s.realInclusion z))) : ℂ_[p.val]) =
      ((s.restricted M B p ι) ((s.label M v) (s.realInclusion z)) : ℂ_[p.val])
    rw [s.mapReal_fixed]

variable {I : Type} [Fintype I] (e : I ≃ InfinitePlace s.L)
    {U : MvPowerSeries I ℂ_[p.val]}

omit [IsGalois ℚ K] in
theorem block_adjoint (h : s.CartierFrame M B p ι e U)
    (i j : InfinitePlace a.F) (z : 𝓞 Fr) :
    let b := fun k => s.bottomBlock (e k)
    Equivalent (biform U (axis b i (s.realEmbedding M B p ι i z)) (axis b j 1))
      (biform U (axis b i 1) (axis b j (s.realEmbedding M B p ι j z))) := by
  let b := fun k => s.bottomBlock (e k)
  have he := adjoint_diagonal h.origin (h.adjoint (s.mapRealInteger z))
    (x := axis b i 1) (y := axis b j 1)
    (axis_bounded _ _ (by simp)) (axis_bounded _ _ (by simp))
  have h₁ : (fun k => s.valueAt M B p ι (e k) (s.mapRealInteger z)) * axis b i 1 =
      axis b i (s.realEmbedding M B p ι i z) := by
    funext k
    simp only [Pi.mul_apply,axis,(s.mapReal_values M B p ι (e k) z).1]
    change s.realEmbedding M B p ι (b k) z * _ = _
    split <;> rename_i hb <;> simp [hb]
  have h₂ : (fun k => s.dualValueAt M B p ι (e k) (s.mapRealInteger z)) * axis b j 1 =
      axis b j (s.realEmbedding M B p ι j z) := by
    funext k
    simp only [Pi.mul_apply,axis,(s.mapReal_values M B p ι (e k) z).2]
    change s.realEmbedding M B p ι (b k) z * _ = _
    split <;> rename_i hb <;> simp [hb]
  rw [h₁,h₂] at he
  exact he
end Colmez.ChosenBottom.Stage
