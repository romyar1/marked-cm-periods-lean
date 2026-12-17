import ColmezArithmetic.SeparationPhaseFrame
import ColmezArithmetic.SeparationPhaseHaar

/-!
# Comparing coordinates on two signed presentations of a fibre

The marked axes identify the two tangent spaces by permutation. The
period condition and the Hermitian isometry follow from that permutation
and the equality of the underlying exponentials.
-/
noncomputable section
open New New.Variety New.Arakelov New.Space NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
variable {E F : Type} [Field E] [CMType E] [Field F] [CMType F]
    {I : Type} (e : InfinitePlace E ≃ I) (f : InfinitePlace F ≃ I)

def permute : TorusSpace E ≃L[ℂ] TorusSpace F :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z v => z (e.symm (f v.1),v.2)
    invFun := fun z v => z (f.symm (e v.1),v.2)
    left_inv := by intro z; funext v; simp
    right_inv := by intro z; funext v; simp
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem permute_form (z w : TorusSpace E) :
    fockForm _ (permute e f z) (permute e f w) = fockForm _ z w := by
  rw [fockForm_apply,fockForm_apply,dotProduct,dotProduct]
  exact ((f.trans e.symm).prodCongr (Equiv.refl Unit)).sum_comp (fun i => star (z i) * w i)

theorem permute_axes {n : ℕ} (i : I ≃ Fin n) {u v : Fin n → ℂ} {s t : I → ℂ}
    (hu : ∀ j, u j ≠ 0) (hv : ∀ j, v j ≠ 0) (hs : ∀ j, s j ≠ 0) (ht : ∀ j, t j ≠ 0)
    (he : u = v) (hst : s = t) (z : TorusSpace E) :
    Axis.linear f i hv ht (permute e f z) = Axis.linear e i hu hs z := by
  funext j
  rw [Axis.linear_apply,Axis.linear_apply]
  change v j / t (i.symm j) * z (e.symm (f (f.symm (i.symm j))),()) = _
  rw [Equiv.apply_symm_apply,he,hst]

namespace IntegralSection.Chart
variable [WeilData E] [WeilData F] {L : Type} [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ τ : L →+* ℂ}
    {C : H.Chart σ E} {D : H.Chart τ F} {k : H.I}
    (R : C.Local k) (T : D.Local k)

set_option maxHeartbeats 1100000 in
theorem Local.norm_eq_of_axes (hc : C.Covers) (hd : D.Signed)
    (ha : R.F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E))
    (hb : T.F.Multiplier (realLattice F Unit) (fockForm _) (signedFactor F))
    (hp : ∀ z, (D.e (permute e f z)).left = (C.e z).left)
    {c d : ℂ} (h₁ : C.read H.S = sectionFn E c) (h₂ : D.read H.S = sectionFn F d) :
    ‖c‖ = ‖d‖ := by
  have hl (l : TorusSpace E) (hl : l ∈ realLattice E Unit) : permute e f l ∈ realLattice F Unit := by
    rw [← D.kernel,← map_zero D.e]
    apply Over.OverMorphism.ext
    rw [← map_zero (permute e f),hp,hp,(C.kernel _).mpr hl,map_zero]
  have hr := R.unique_reading T (permute e f) hc ha hb hp hl (permute_form e f)
  have h := C.same_norm D hd (permute e f) hl (permute_form e f) hr
  rw [h₁,h₂,torusNormSq_section,torusNormSq_section] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end IntegralSection.Chart
end Colmez.Vacuum
