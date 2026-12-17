import ColmezArithmetic.MeasuredModels
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A change of trivialization for the paired local CM lines

The scalar dual of the order is the extended codifferent. At each
prime, trivialize it up to a unit and carry the reciprocal vector by
the adjoint of the inverse. Pairing with every coordinate of the
order tests exactly the same local membership as before.
-/
noncomputable section
open NumberField Module New.Colmez TensorProduct SharedLean.CM
open scoped Classical TensorProduct
namespace Colmez.Measured

structure LocalChange (E L : Type) [Field E] [Field L] (P : Ideal (𝓞 L)) where
  T : Dual (𝓞 L) (DeRhamFiber E (𝓞 L)) →ₗ[𝓞 L] DeRhamFiber E (𝓞 L)
  U : DeRhamFiber E (𝓞 L) →ₗ[𝓞 L] Dual (𝓞 L) (DeRhamFiber E (𝓞 L))
  d : 𝓞 L
  unit : d ∉ P
  back : ∀ ξ, U (T ξ) = d • ξ
  action : ∀ (a : 𝓞 E) ξ, T (ξ ∘ₗ deRhamAction E (𝓞 L) a) =
    deRhamAction E (𝓞 L) a (T ξ)

variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] {P : Ideal (𝓞 L)}

omit [NumberField L] in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1400000 in
theorem local_change (E : Type) [Field E] [NumberField E] (hp : P.IsMaximal) :
    Nonempty (LocalChange E L P) := by
  obtain ⟨F,hF⟩ := Codifferent.dualLine E (𝓞 L)
  let D := DeRhamFiber E (𝓞 L)
  let H := Codifferent.line E (𝓞 L)
  obtain ⟨u,y,d,hd,hu⟩ := invertible_at_base (S := D) (M := H) P
  let v : D →ₗ[𝓞 L] H := ((LinearMap.id (R := D) (M := D)).smulRight y).restrictScalars (𝓞 L)
  refine ⟨⟨u.restrictScalars (𝓞 L) ∘ₗ F.toLinearMap,F.symm.toLinearMap ∘ₗ v,d,hd,?_,?_⟩⟩
  · intro ξ
    change F.symm (u (F ξ) • y) = _
    rw [hu,algebraMap_smul,map_smul,LinearEquiv.symm_apply_apply]
  · intro a ξ
    change u (F (ξ ∘ₗ _)) = ((1 : 𝓞 L) ⊗ₜ[ℤ] a) * u (F ξ)
    rw [hF,map_smul,smul_eq_mul]

namespace LocalChange
variable (C : LocalChange E L P)

omit [NumberField E] [NumberField L] in
theorem mul_action (r : DeRhamFiber E (𝓞 L)) (ξ : Dual (𝓞 L) (DeRhamFiber E (𝓞 L))) :
    C.T (ξ ∘ₗ LinearMap.mulLeft (𝓞 L) r) = r * C.T ξ := by
  let f : DeRhamFiber E (𝓞 L) →ₗ[𝓞 L] Dual (𝓞 L) (DeRhamFiber E (𝓞 L)) :=
    { toFun := fun u => ξ ∘ₗ LinearMap.mulLeft (𝓞 L) u
      map_add' := by intro a b; exact LinearMap.ext fun x => (congrArg ξ (add_mul a b x)).trans (map_add ξ _ _)
      map_smul' := by intro a b; exact LinearMap.ext fun x => (congrArg ξ (smul_mul_assoc a b x)).trans (map_smul ξ a _) }
  suffices C.T ∘ₗ f = LinearMap.mulRight (𝓞 L) (C.T ξ) from LinearMap.congr_fun this r
  apply (TensorProduct.isBaseChange ℤ (𝓞 E) (𝓞 L)).algHom_ext
  exact fun a => C.action a ξ

def carry (r : DeRhamFiber E (𝓞 L)) : Dual (𝓞 L) (DeRhamFiber E (𝓞 L)) :=
  (Dual.eval (𝓞 L) _ r).comp C.U

omit [NumberField E] [NumberField L] in
theorem carry_pair (r : DeRhamFiber E (𝓞 L)) (ξ : Dual (𝓞 L) (DeRhamFiber E (𝓞 L))) :
    C.carry r (C.T ξ) = C.d * ξ r := by
  change C.U (C.T ξ) r = _
  rw [C.back]
  rfl

def entry (φ : K →ₐ[ℚ] L) (ρ : E →ₐ[ℚ] K) : Dual (𝓞 L) (DeRhamFiber E (𝓞 L)) :=
  (LinearMap.proj ρ).comp (tensorValues E φ)

theorem membership (φ : K →ₐ[ℚ] L) (hp : P.IsPrime) (v : (E →ₐ[ℚ] K) → L) :
    integralAt φ P v ↔ ∃ s : 𝓞 L, s ∉ P ∧
      ∃ ξ : Dual (𝓞 L) (DeRhamFiber E (𝓞 L)), ∀ ρ,
        (ξ (C.T (entry φ ρ)) : L) = (s : L) * v ρ := by
  rw [integralAt_tensor]
  constructor
  · rintro ⟨s,hs,r,hr⟩
    refine ⟨C.d * s,hp.mul_notMem C.unit hs,C.carry r,fun ρ => ?_⟩
    rw [C.carry_pair]
    change (C.d : L) * (tensorValues E φ r ρ : L) = (C.d : L) * (s : L) * v ρ
    rw [hr,mul_assoc]
  · rintro ⟨s,hs,ξ,hξ⟩
    obtain ⟨r,hr⟩ := (Module.bijective_dual_eval (𝓞 L) (DeRhamFiber E (𝓞 L))).surjective (ξ ∘ₗ C.T)
    refine ⟨s,hs,r,fun ρ => ?_⟩
    exact (congrArg (algebraMap (𝓞 L) L) (LinearMap.congr_fun hr (entry φ ρ))).trans (hξ ρ)

end LocalChange
end Colmez.Measured
