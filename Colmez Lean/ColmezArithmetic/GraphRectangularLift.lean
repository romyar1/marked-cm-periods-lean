import ColmezArithmetic.GraphRectangular
import ColmezArithmetic.GraphRectangularTangent

/-!
# Linear lifts of the integral homomorphism at every complex embedding

The exponential of the target gives existence. Uniqueness follows
because the difference takes values in a discrete lattice and vanishes
at zero. The same linear map lifts the morphism of complex fibres.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CommRingCat NumberField
namespace Colmez.CMExponential
open Colmez.Graph Vacuum.Refinement
variable {n m : ℕ} {E E' L : Type} [Field E] [NumberField E] [Field E'] [NumberField E']
    [Field L] [NumberField L] {σ : L →+* ℂ}
    {e : Fin n → E →ₐ[ℚ] L} {e' : Fin m → E' →ₐ[ℚ] L}
    {Λ : Submodule ℤ (Fin n → ℂ)} {Λ' : Submodule ℤ (Fin m → ℂ)}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E') B]
    (U : CMExponential A e σ Λ) (V : CMExponential B e' σ Λ')

theorem linear_lift_unique {f k : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ)}
    (he : ∀ z, V.u (f z) = V.u (k z)) : f = k := by
  let := V.lattice
  let d : (Fin n → ℂ) → Λ' := fun z =>
    ⟨f z - k z,(V.ker _).mp (by rw [map_sub,he,sub_self])⟩
  have hc : Continuous d := (f.continuous.sub k.continuous).subtype_mk _
  apply ContinuousLinearMap.ext
  intro z
  have hz : f z - k z = f 0 - k 0 :=
    congrArg Subtype.val (hc.isConst_of_preconnectedSpace z 0)
  simpa only [map_zero,sub_zero,sub_eq_zero] using hz

theorem rectangular_lift (g : A ⟶ B) [IsAdditive g] :
    ∃! f : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ), ∀ z, V.u (f z) = U.u z ≫ g := by
  let γ := (compHom g).comp U.u
  obtain ⟨f,hf⟩ := V.universal γ ((U.hol 0).comp_hom g.left)
  exact ⟨f,hf,fun k hk => V.linear_lift_unique (fun z => (hk z).trans (hf z).symm)⟩

theorem rectangular_lift_periods {g : A ⟶ B} [IsAdditive g]
    {f : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ)} (hf : ∀ z, V.u (f z) = U.u z ≫ g) :
    ∀ z ∈ Λ, f z ∈ Λ' := by
  intro z hz
  exact (V.ker _).mp (by rw [hf,(U.ker _).mpr hz,AddMonObj.zero_comp])

theorem rectangular_lift_fibre {g : A ⟶ B} {f : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ)}
    (hf : ∀ z, V.u (f z) = U.u z ≫ g) (z : Fin n → ℂ) :
    V.fibreMap (f z) = U.fibreMap z ≫ fibreHom σ g := by
  apply pointMap.injective
  rw [point_fibreHom,point_fibre,point_fibre,hf]

end Colmez.CMExponential
