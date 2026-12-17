import ColmezArithmetic.MeasuredOrder
import ColmezArithmetic.ExtensionBaseCyclic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Splitting the integral tensor algebra by its embeddings

The scalar-extended CM integers map onto the full coordinate order.
Pairing with the trace-dual basis reads off every integral coefficient,
so this presentation of the order is faithful.
-/

noncomputable section
open NumberField New.Colmez Module Finset TensorProduct
open scoped Classical TensorProduct
namespace Colmez.Measured
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L]

def embeddingsInt (E : Type) [Field E] [NumberField E] (φ : K →ₐ[ℚ] L) :
    (𝓞 E) →ₗ[ℤ] ((E →ₐ[ℚ] K) → 𝓞 L) :=
  (AddMonoidHom.mk' (fun a ρ => integralLabel (φ.comp ρ) a)
    (by intro a b; funext ρ; exact map_add _ _ _)).toIntLinearMap

def tensorValues (E : Type) [Field E] [NumberField E] (φ : K →ₐ[ℚ] L) :
    DeRhamFiber E (𝓞 L) →ₗ[𝓞 L] ((E →ₐ[ℚ] K) → 𝓞 L) :=
  (TensorProduct.isBaseChange ℤ (𝓞 E) (𝓞 L)).lift (embeddingsInt E φ)

variable (φ : K →ₐ[ℚ] L)

theorem tensorValues_one (a : 𝓞 E) :
    tensorValues E φ ((1 : 𝓞 L) ⊗ₜ[ℤ] a) = fun ρ => integralLabel (φ.comp ρ) a :=
  (TensorProduct.isBaseChange ℤ (𝓞 E) (𝓞 L)).lift_eq (embeddingsInt E φ) a

theorem tensorValues_range :
    LinearMap.range (tensorValues E φ) = order E φ := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨u,rfl⟩
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul z a =>
      have hz : z ⊗ₜ[ℤ] a = z • ((1 : 𝓞 L) ⊗ₜ[ℤ] a) := by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [hz,map_smul,tensorValues_one]
      exact Submodule.smul_mem _ _ (conjVec_mem_typeLattice _ a)
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,tensorValues_one φ a⟩

variable [IsGalois ℚ K] (ρ₀ : E →ₐ[ℚ] K)

include ρ₀ in
theorem trace_sum (x : E) : ∑ ρ : E →ₐ[ℚ] K, φ (ρ x) = algebraMap ℚ L (Algebra.trace ℚ E x) := by
  let σ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let f := fun ρ : E →ₐ[ℚ] K => (σ.comp φ).comp ρ
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
    · intro ρ τ h
      exact AlgHom.ext fun a => (σ.comp φ).injective (AlgHom.congr_fun h a)
    · rw [AlgHom.card ℚ E ℂ]
      apply AlgHom.card_of_splits
      intro a
      rw [← minpoly.algHom_eq ρ₀ ρ₀.injective a]
      exact Normal.splits (inferInstance : Normal ℚ K) (ρ₀ a)
  apply (show Function.Injective σ from σ.injective)
  rw [map_sum,σ.commutes,trace_eq_sum_embeddings ℂ]
  exact Fintype.sum_equiv (Equiv.ofBijective f hf) _ _ (fun _ => rfl)

include ρ₀ in
theorem tensor_pair (a b : 𝓞 E) :
    (∑ ρ, (tensorValues E φ ((1 : 𝓞 L) ⊗ₜ[ℤ] a) ρ : L) *
      (tensorValues E φ ((1 : 𝓞 L) ⊗ₜ[ℤ] b) ρ : L)) =
    algebraMap ℚ L (Algebra.trace ℚ E ((a : E) * b)) := by
  rw [tensorValues_one,tensorValues_one,← trace_sum φ ρ₀]
  exact sum_congr rfl fun ρ _ => by rw [map_mul,map_mul]; rfl

def traceCoordinate (i : Free.ChooseBasisIndex ℤ (𝓞 E)) :
    ((E →ₐ[ℚ] K) → 𝓞 L) →ₗ[𝓞 L] L :=
  ∑ ρ, (LinearMap.proj (R := 𝓞 L) (φ := fun _ => 𝓞 L) ρ).smulRight
    (φ (ρ ((integralBasis E).traceDual i)))

include ρ₀ in
theorem traceCoordinate_eq (i : Free.ChooseBasisIndex ℤ (𝓞 E)) :
    (traceCoordinate φ i).comp (tensorValues E φ) =
      (Algebra.linearMap (𝓞 L) L).comp (((RingOfIntegers.basis E).baseChange (𝓞 L)).coord i) := by
  apply ((RingOfIntegers.basis E).baseChange (𝓞 L)).ext
  intro j
  rw [LinearMap.comp_apply,LinearMap.comp_apply,Basis.coord_apply,Basis.repr_self,
    Finsupp.single_apply,Basis.baseChange_apply,tensorValues_one]
  change (traceCoordinate φ i) _ = algebraMap (𝓞 L) L _
  unfold traceCoordinate
  rw [LinearMap.sum_apply]
  change (∑ ρ : E →ₐ[ℚ] K, φ (ρ (algebraMap (𝓞 E) E (RingOfIntegers.basis E j))) *
    φ (ρ ((integralBasis E).traceDual i))) = _
  simp only [← integralBasis_apply,← map_mul,trace_sum φ ρ₀,Basis.trace_mul_traceDual,
    apply_ite (algebraMap ℚ L),apply_ite (algebraMap (𝓞 L) L),map_zero,map_one]

include ρ₀ in
theorem tensorValues_injective : Function.Injective (tensorValues E φ) := by
  intro u v h
  apply ((RingOfIntegers.basis E).baseChange (𝓞 L)).repr.injective
  apply Finsupp.ext
  intro i
  apply RingOfIntegers.coe_injective
  have he := congrArg (traceCoordinate φ i) h
  rw [← LinearMap.comp_apply,← LinearMap.comp_apply,traceCoordinate_eq φ ρ₀] at he
  exact he

def tensorOrder : DeRhamFiber E (𝓞 L) ≃ₗ[𝓞 L] order E φ :=
  LinearEquiv.ofBijective ((tensorValues E φ).codRestrict (order E φ)
    (fun u => (tensorValues_range φ).le (LinearMap.mem_range_self _ u))) (by
      refine ⟨fun _ _ h => tensorValues_injective φ ρ₀ (congrArg Subtype.val h),fun r => ?_⟩
      obtain ⟨u,hu⟩ := (tensorValues_range φ).ge r.property
      exact ⟨u,Subtype.ext hu⟩)

theorem tensorOrder_val (u : DeRhamFiber E (𝓞 L)) :
    (tensorOrder φ ρ₀ u).val = tensorValues E φ u := rfl

end Colmez.Measured
