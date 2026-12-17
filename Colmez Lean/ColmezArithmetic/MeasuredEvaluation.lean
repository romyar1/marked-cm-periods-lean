import ColmezArithmetic.MeasuredCommon
import ColmezArithmetic.MeasuredReciprocity

/-!
# Evaluation of each opposite class on the local pair

In the common order and its dual, every integral representative of
a coordinate differential pairs with every integral representative
of the corresponding opposite by the product of their two scalars.
Distinct marked coordinates pair to zero.
-/
noncomputable section
open NumberField Module New.Colmez SharedLean.CM
open scoped Classical
namespace Colmez.CMModel.LocalLines
open Measured

variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} {A : CMModel η S}
    {P : Ideal (𝓞 A.L)} (l : A.LocalLines P)

theorem first_pair (i j : Fin A.n) (a b : A.L) (ξ : Dual (𝓞 A.L) A.C.lattice)
    (hξ : ∀ v, (ξ v : A.L) = a * v.val j) (r : DeRhamFiber E (𝓞 A.L))
    (hr : ∀ ρ, (tensorValues E A.φ r ρ : A.L) = b * opposite A.τ l.F.m i ρ) :
    (l.first ξ r : A.L) = if j = i then a * b else 0 := by
  change (ξ (tensorOrbit A.τ A.φ l.ρ l.F A.frame r) : A.L) = _
  have he : tensorField E A.φ r = b • opposite A.τ l.F.m i := funext hr
  rw [hξ,tensorOrbit_apply,he,map_smul,lifted_opposite A.τ A.φ l.F A.distinct A.frame,
    smul_eq_mul,mul_ite,mul_ite,mul_one,mul_zero,mul_zero]

theorem second_pair (i j : Fin A.n) (a b : A.L) (ξ : Dual (𝓞 A.L) A.D.lattice)
    (hξ : ∀ v, (ξ v : A.L) = a * v.val j) (u : Dual (𝓞 A.L) (DeRhamFiber E (𝓞 A.L)))
    (hu : ∀ ρ, (u (l.change.T (LocalChange.entry A.φ ρ)) : A.L) =
      b * opposite A.transposeLabels l.G.m i ρ) :
    (u (l.second ξ) : A.L) = if j = i then a * b else 0 := by
  let c : 𝓞 A.L := ξ ⟨l.G.m,l.G.mem⟩
  have hc : (c : A.L) = a * l.G.m j := hξ _
  let q := tensorOrbit A.transposeLabels A.φ l.ρ l.G A.transpose_frame
  have he : ξ ∘ₗ q = c • LocalChange.entry A.φ (A.transposeLabels j) := by
    apply LinearMap.ext
    intro r
    apply RingOfIntegers.coe_injective
    change (ξ (q r) : A.L) = (c : A.L) * (tensorValues E A.φ r (A.transposeLabels j) : A.L)
    rw [hξ,hc]
    change a * ((tensorValues E A.φ r (A.transposeLabels j) : A.L) * l.G.m j) = _
    ring
  change (u (l.change.T (ξ ∘ₗ q)) : A.L) = _
  rw [he,map_smul,map_smul]
  change (c : A.L) * (u (l.change.T (LocalChange.entry A.φ (A.transposeLabels j))) : A.L) = _
  have hp := lifted_opposite A.transposeLabels A.φ l.G
    (dualLabel_involution.injective.comp A.distinct) A.transpose_frame i j
  change opposite A.transposeLabels l.G.m i (A.transposeLabels j) * l.G.m j = _ at hp
  rw [hc,hu]
  calc
    _ = a * b * (opposite A.transposeLabels l.G.m i (A.transposeLabels j) * l.G.m j) := by ring
    _ = _ := by rw [hp,mul_ite,mul_one,mul_zero]

end Colmez.CMModel.LocalLines
