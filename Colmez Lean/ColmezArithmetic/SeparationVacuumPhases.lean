import ColmezArithmetic.SeparationVacuumMap
import ColmezArithmetic.SeparationVacuumCyclotomic

/-!
# Exact phases in the transported finite coordinates

The Tate multiplier and the equality of skew pairings give the
cocycle at every displacement. The separate congruence modulo four
is used only for the integral lattice sign.
-/

noncomputable section
open New New.Space New.stdLattice NumberField Matrix
open scoped Classical Matrix
namespace Colmez.Vacuum

variable {E : Type} [Field E] [CMType E] [W : WeilData E]

omit W in
private theorem trace_gap {t j j' : E} (hj : IsIntegral ℤ ((1-j⁻¹)/2))
    (he : j' = j / t) (d : 𝓞 E) (h4 : t - 1 = 4 * (d : E)) :
    IsIntegral ℤ (((1-j⁻¹)/2 - (1-j'⁻¹)/2) * 2⁻¹) := by
  have hj' : IsIntegral ℤ j⁻¹ := by
    have h₂ : IsIntegral ℤ (2 : E) := by
      rw [show (2 : E) = 1+1 by norm_num]
      exact isIntegral_one.add isIntegral_one
    have he' := isIntegral_one.sub (h₂.mul hj)
    rwa [show (1 : E) - 2 * ((1-j⁻¹)/2) = j⁻¹ by ring] at he'
  have hu : ((1-j⁻¹)/2 - (1-j'⁻¹)/2) * 2⁻¹ = (d : E) * j⁻¹ := by
    rw [he, inv_div, show t / j = t * j⁻¹ from div_eq_mul_inv ..]
    linear_combination j⁻¹ / 4 * h4
  rw [hu]
  exact d.property.mul hj'

variable (P : PlaceEmbedding E) [W' : WeilData (WithPlaceEmbedding E P)] (σ : ℂ ≃+* ℂ)
local notation "E₁" => WithPlaceEmbedding E P

/-- The equality in the finite Weil pairing, with the actual
cyclotomic multiplier of the automorphism. -/
def Pairing : Prop :=
  (show 𝔸f E from algebraMap E₁ (𝔸f E₁) W'.j * W'.α.val * star W'.α.val) =
    (cyclotomic E σ).val.val * (algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val)

theorem pairing_of_tate {t : E} (ht : t ≠ 0) (hj : (show E from W'.j) = W.j / t)
    {u : (𝔸f E)ˣ} (hu : u.val * star u.val = (cyclotomic E σ).val.val * algebraMap E (𝔸f E) t)
    (ha : (show 𝔸f E from W'.α.val) = u.val * W.α.val) : Pairing P σ := by
  change algebraMap E (𝔸f E) (show E from W'.j) * (show 𝔸f E from W'.α.val) *
    star (show 𝔸f E from W'.α.val) = _
  rw [hj, ha, star_mul]
  calc
    _ = algebraMap E (𝔸f E) (W.j / t) * (u.val * star u.val) * W.α.val * star W.α.val := by ring
    _ = (cyclotomic E σ).val.val *
        (algebraMap E (𝔸f E) (W.j / t) * algebraMap E (𝔸f E) t * W.α.val * star W.α.val) := by
      rw [hu]
      ring
    _ = _ := by rw [← map_mul, div_mul_cancel₀ _ ht]

theorem map_self_dual (h : Pairing P σ) (x : 𝔸f E) :
    σ (selfDualAddChar E x) = selfDualAddChar E₁ x := by
  have he := map_additive E σ (algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val * x)
  rw [← mul_assoc, ← (show (show 𝔸f E from
    algebraMap E₁ (𝔸f E₁) W'.j * W'.α.val * star W'.α.val) = _ from h)] at he
  exact he

theorem gap_integral {t : E} (hj : (show E from W'.j) = W.j / t)
    (d : 𝓞 E) (h4 : t - 1 = 4 * (d : E)) :
    ((traceOneAdele (E := E)) - (show 𝔸f E from (traceOneAdele (E := E₁)))) * half ∈ Ô E := by
  change (algebraMap E (𝔸f E) ((1-W.j⁻¹)/2) -
    algebraMap E (𝔸f E) ((1-(show E from W'.j)⁻¹)/2)) * algebraMap E (𝔸f E) (2⁻¹) ∈ Ô E
  rw [← map_sub, ← map_mul]
  exact algebraMap_mem_Ô.mpr (trace_gap W.isIntegral_traceOne hj d h4)

theorem phases (h : Pairing P σ) {t : E} (hj : (show E from W'.j) = W.j / t)
    (d : 𝓞 E) (h4 : t - 1 = 4 * (d : E)) (n : Type) [Fintype n] :
    Phases (E := E) (E' := E₁) (σ : ℂ →+* ℂ) (AddMonoidHom.id _) n := by
  refine ⟨fun _ hx => hx, fun x hx => ?_, fun x y => map_self_dual P σ h _⟩
  let χ : AddChar (𝔸f E) ℂ := selfDualAddChar E₁
  let b : 𝔸f E := traceOneAdele (E := E₁)
  change σ (selfDualAddChar E (traceOneAdele * half * (star x ⬝ᵥ x))) =
    χ (b * (half (E := E)) * (star x ⬝ᵥ x))
  refine (map_self_dual P σ h _).trans ?_
  change χ (traceOneAdele * half * (star x ⬝ᵥ x)) = _
  let D := (traceOneAdele (E := E)) - (show 𝔸f E from (traceOneAdele (E := E₁)))
  have hD : D * half * (star x ⬝ᵥ x) ∈ Ô E := mul_mem (gap_integral P hj d h4)
    (star_dotProduct_mem hx hx)
  have he : traceOneAdele (E := E) * half * (star x ⬝ᵥ x) =
      (show 𝔸f E from (traceOneAdele (E := E₁))) * half * (star x ⬝ᵥ x) +
        D * half * (star x ⬝ᵥ x) := by unfold D; ring
  have hχ : χ (D * half * (star x ⬝ᵥ x)) = 1 :=
    selfDualAddChar_eq_one_of_mem (E := E₁) hD
  rw [he, AddChar.map_add_eq_mul, hχ, mul_one]

end Colmez.Vacuum
