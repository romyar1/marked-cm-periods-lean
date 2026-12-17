import ColmezArithmetic.SeparationWeilExponential
import ColmezArithmetic.SeparationIntegralAxes

/-!
# A CM exponential in the specified marked coordinates

The arbitrary scale variant works with a predetermined set of Hodge
axes. The unscaled version simply relabels the places.
-/
noncomputable section
open New New.Arakelov New.Space CategoryTheory AlgebraicGeometry NumberField CommRingCat
open scoped Classical
namespace Colmez.CMExponential
open Vacuum
variable {E L : Type} [Field E] [CMType E] [Field L] [NumberField L]
    {n : ℕ} {d : Fin n → E →ₐ[ℚ] L} {σ : L →+* ℂ}
    {A : Over (Spec (of (𝓞 L)))} [AddObj A] [ModuleObj (𝓞 E) A]
    {Q : Over (Spec (of ℂ))} [AddObj Q] [ModuleObj (𝓞 E) Q]
    {p : (Over.map (complexBase σ)).obj Q ⟶ A}
    (hp : IsGroupBaseChange (R := 𝓞 E) _ p)
    (u : Uniformisation Q (TorusSpace E))
    (act : ∀ (a : 𝓞 E) z, u.expMap (fun i => Φ i.1 (a : E) * z i) = a • u.expMap z)
    {I : Type} (e : InfinitePlace E ≃ I) (i : I ≃ Fin n)
    (ha : ∀ w : InfinitePlace E, ∀ a : 𝓞 E, σ (d (i (e w)) a) = Φ w a)

include hp act ha in
set_option maxHeartbeats 1200000 in
theorem of_marked_axes {t : Fin n → ℂ} {s : I → ℂ}
    (ht : ∀ k, t k ≠ 0) (hs : ∀ j, s j ≠ 0) :
    ∃ U : CMExponential A d σ (transportedLattice u (Axis.linear e i ht hs)),
      ∀ z, atGeneric (O := ℂ) u.expMap z ≫ p.left =
        (U.u (Axis.linear e i ht hs z)).left := by
  apply of_uniformisation hp u (Axis.linear e i ht hs)
  intro a z
  rw [← Axis.linear_action e i ht hs d σ ha,ContinuousLinearEquiv.symm_apply_apply]
  exact act a z

def placeCoordinates (j : InfinitePlace E ≃ Fin n) : TorusSpace E ≃L[ℂ] (Fin n → ℂ) :=
  Axis.linear (Equiv.refl _) j (t := fun _ => 1) (s := fun _ => 1)
    (fun _ => one_ne_zero) (fun _ => one_ne_zero)

theorem placeCoordinates_apply (j : InfinitePlace E ≃ Fin n) (z : TorusSpace E) (k : Fin n) :
    placeCoordinates j z k = z (j.symm k,()) := by
  simp [placeCoordinates,Axis.linear_apply]

theorem placeCoordinates_scaled (j : InfinitePlace E ≃ Fin n)
    {t : Fin n → ℂ} (ht : ∀ k, t k ≠ 0) :
    Axis.linear (Equiv.refl _) j ht (s := fun w => t (j w)) (fun w => ht (j w)) =
      placeCoordinates j := by
  ext z k
  rw [Axis.linear_apply,placeCoordinates_apply,Equiv.apply_symm_apply,div_self (ht _),one_mul]
  rfl

include hp act in
theorem of_places (j : InfinitePlace E ≃ Fin n)
    (hj : ∀ w : InfinitePlace E, ∀ a : 𝓞 E, σ (d (j w) a) = Φ w a) :
    ∃ U : CMExponential A d σ (transportedLattice u (placeCoordinates j)),
      ∀ z, atGeneric (O := ℂ) u.expMap z ≫ p.left = (U.u (placeCoordinates j z)).left :=
  of_marked_axes hp u act (Equiv.refl _) j hj (t := fun _ => 1) (s := fun _ => 1)
    (fun _ => one_ne_zero) (fun _ => one_ne_zero)

end Colmez.CMExponential
