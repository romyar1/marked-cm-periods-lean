import ColmezArithmetic.ExtensionBaseDatum
import ColmezArithmetic.GraphFibre

/-!
# The period construction preserves the actual uniformisation

Equality of the lifted points identifies the map, and its kernel already
determines the period lattice. This lets us keep the conjugate frames
and their Riemann forms after constructing the CM exponentials.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.CMExponential
open Vacuum.Refinement
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {n : ℕ}
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {e : Fin n → E →ₐ[ℚ] L} {σ : L →+* ℂ} {Λ : Submodule ℤ (Fin n → ℂ)}
    {V : A.left.Opens} {z : Fin n → Γ(A.left,V)}
    {κ : ℝ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hz : IsLieChart A (genericBase L) V z (fun a : 𝓞 E => Matrix.diagonal fun i => e i a))

omit [NumberField L] [ModuleObj (𝓞 E) A] in
private theorem uniform_eq (u v : Uniformisation (fibre σ A) (Fin n → ℂ))
    (h : ∀ x, u.expMap x = v.expMap x) : u = v := by
  have he : u.expMap = v.expMap := AddMonoidHom.ext h
  have hl : u.lattice = v.lattice := by
    ext x
    rw [u.eq_zero_iff,v.eq_zero_iff,he]
  cases u
  cases v
  cases he
  cases hl
  rfl

include hz in
set_option maxHeartbeats 1250000 in
theorem of_uniform_period {v : Uniformisation (fibre σ A) (Fin n → ℂ)}
    (hd : IsPeriodDatumOn A z σ (pointMap.toAddMonoidHom.comp v.expMap) v.lattice P κ)
    (hl : v.lattice = Λ) (hp : P.det ≠ 0)
    (hc : ∀ a : 𝓞 E, (Matrix.diagonal fun i => σ (e i a)) * P =
      P * Matrix.diagonal fun i => σ (e i a)) :
    ∃ U : CMExponential A e σ Λ, U.uniform = v := by
  subst Λ
  obtain ⟨U,hU⟩ := of_period_spec hz hd hp hc
  refine ⟨U,uniform_eq _ _ fun x => pointMap.injective ?_⟩
  change pointMap (U.fibreMap x) = pointMap (v.expMap x)
  rw [U.point_fibre,hU]
  rfl

end Colmez.CMExponential
