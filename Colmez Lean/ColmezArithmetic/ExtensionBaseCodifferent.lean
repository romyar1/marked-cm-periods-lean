import ColmezArithmetic.ExtensionBaseLine

/-!
# The integral dual of the CM integers

The trace pairing embeds the integral dual in the field. Its image
is a nonzero fractional ideal, hence an invertible module. The
identification carries precomposition by multiplication to the
ordinary action of the ring of integers on the fractional ideal.
-/
noncomputable section
open NumberField Module TensorProduct
open scoped Classical nonZeroDivisors TensorProduct
namespace Colmez.Codifferent
variable (E : Type) [Field E] [NumberField E]

abbrev rationalization :=
  Algebra.IsAlgebraic.isBaseChange_of_isFractionRing ℤ (𝓞 E) ℚ E

abbrev pairing := (Algebra.traceForm ℚ E).toDual (traceForm_nondegenerate ℚ E)

def represent : Dual ℤ (𝓞 E) →ₗ[ℤ] E :=
  ((pairing E).symm.toLinearMap.restrictScalars ℤ).comp (rationalization E).toDual

theorem trace_represent (ξ : Dual ℤ (𝓞 E)) (x : 𝓞 E) :
    Algebra.trace ℚ E (represent E ξ * x) = algebraMap ℤ ℚ (ξ x) := by
  change pairing E ((pairing E).symm ((rationalization E).toDual ξ)) x = _
  rw [LinearEquiv.apply_symm_apply]
  exact (rationalization E).toDual_comp_apply ξ x

theorem injective : Function.Injective (represent E) := by
  intro ξ η h
  exact LinearMap.ext fun x => (IsFractionRing.injective ℤ ℚ) <| by
    rw [← trace_represent,← trace_represent,h]

theorem equivariant (a : 𝓞 E) (ξ : Dual ℤ (𝓞 E)) :
    represent E (ξ ∘ₗ LinearMap.mulLeft ℤ a) = a • represent E ξ := by
  apply (pairing E).injective
  apply (rationalization E).algHom_ext
  intro x
  change Algebra.trace ℚ E (represent E _ * x) =
    Algebra.trace ℚ E (((a : E) * represent E ξ) * x)
  rw [trace_represent,mul_comm (a : E),mul_assoc]
  exact (trace_represent E ξ (a * x)).symm

def lattice : Submodule (𝓞 E) E where
  carrier := LinearMap.range (represent E)
  zero_mem' := (LinearMap.range (represent E)).zero_mem
  add_mem' := (LinearMap.range (represent E)).add_mem
  smul_mem' := by
    rintro a _ ⟨ξ,rfl⟩
    exact ⟨_,equivariant E a ξ⟩

def identification : Dual ℤ (𝓞 E) ≃ₗ[ℤ] lattice E :=
  LinearEquiv.ofInjective (represent E) (injective E)

theorem identification_mul (a : 𝓞 E) (ξ : Dual ℤ (𝓞 E)) :
    identification E (ξ ∘ₗ LinearMap.mulLeft ℤ a) = a • identification E ξ :=
  Subtype.ext (equivariant E a ξ)

theorem isUnit : IsUnit (lattice E) := by
  have hfg : (lattice E).FG := by
    apply Submodule.FG.of_restrictScalars ℤ
    exact Module.Finite.iff_fg.mp
      (show Module.Finite ℤ (LinearMap.range (represent E)) by infer_instance)
  let I : FractionalIdeal (𝓞 E)⁰ E := ⟨_,FractionalIdeal.isFractional_of_fg hfg⟩
  have hI : I ≠ 0 := by
    intro he
    have hb : lattice E = ⊥ := FractionalIdeal.coeToSubmodule_eq_bot.mpr he
    obtain ⟨ξ,hξ⟩ := exists_ne (0 : Dual ℤ (𝓞 E))
    have hx : represent E ξ ∈ lattice E := ⟨ξ,rfl⟩
    rw [hb,Submodule.mem_bot] at hx
    exact hξ (injective E (hx.trans (map_zero _).symm))
  exact (isUnit_iff_ne_zero.mpr hI).map (FractionalIdeal.coeSubmoduleHom (𝓞 E)⁰ E)

instance : Module.Invertible (𝓞 E) (lattice E) :=
  inferInstanceAs (Module.Invertible (𝓞 E) (isUnit E).unit)

end Colmez.Codifferent
