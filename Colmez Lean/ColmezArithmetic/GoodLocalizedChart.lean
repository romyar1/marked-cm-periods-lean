import ColmezArithmetic.GoodUnitSpan
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The local linear chart at a prime gives the unit coordinate lattice
-/

noncomputable section
namespace Colmez.Local.Good

open New NumberField
open scoped Classical
attribute [local instance] periodPrime

variable {L U T : Type} [Field L] [NumberField L] (p : Nat.Primes)
    (φ : L →+* PadicAlgCl p.val)

theorem integral_unit_norm {d : 𝓞 L} (hd : d ∉ (placeOfEmb φ).asIdeal) :
    ‖φ d‖ = 1 :=
  le_antisymm (norm_le_one_of_isIntegral φ d.prop) (not_lt.mp (fun h => hd
    ((mem_placeOfEmb φ d).mpr h)))

theorem localization_integral {g : 𝓞 L} (hg : g ∉ (placeOfEmb φ).asIdeal)
    (ρ : Localization.Away g →+* L)
    (hρ : ρ.comp (algebraMap (𝓞 L) (Localization.Away g)) = algebraMap (𝓞 L) L)
    {x : L} (hx : x ∈ Set.range ρ) : ‖φ x‖ ≤ 1 := by
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj g y
  have hρ' (b : 𝓞 L) : ρ (algebraMap (𝓞 L) (Localization.Away g) b) = b :=
    RingHom.congr_fun hρ b
  have he := congrArg ρ ha
  rw [map_mul,map_pow,hρ',hρ'] at he
  have h := congrArg (fun t => ‖φ t‖) he
  simp only [map_mul,map_pow,norm_mul,norm_pow,integral_unit_norm p φ hg,one_pow,mul_one] at h
  exact h.trans_le (norm_le_one_of_isIntegral φ a.prop)

/-- After extending scalars, vectors in the localized Lie lattice
are integral. The reverse inclusion only needs the prime-to-place
multiples of the inverse images of standard basis vectors. -/
theorem coordinateLattice_of_local_basis [Fintype T] [DecidableEq T]
    (M : Submodule (𝓞 L) (U → L)) (C : (U → L) ≃ₗ[L] (T → L))
    {g : 𝓞 L} (hg : g ∉ (placeOfEmb φ).asIdeal) (ρ : Localization.Away g →+* L)
    (hρ : ρ.comp (algebraMap (𝓞 L) (Localization.Away g)) = algebraMap (𝓞 L) L)
    (hi : ∀ v ∈ M, ∀ t, C v t ∈ Set.range ρ)
    (hs : ∀ v : U → L, (∀ t, C v t ∈ Set.range ρ) →
      ∃ d : 𝓞 L, d ∉ (placeOfEmb φ).asIdeal ∧ d • v ∈ M) :
    CoordinateLattice (fun (m : M) t => (φ (C m.val t) : ℂ_[p.val])) := by
  apply coordinateLattice_of_units
  · intro m t
    rw [PadicComplex.norm_extends]
    exact localization_integral p φ hg ρ hρ (hi m.val m.prop t)
  intro t
  let v := C.symm (Pi.single t 1)
  have hv : C v = Pi.single t 1 := C.apply_symm_apply _
  obtain ⟨d,hd,hm⟩ := hs v (fun i => by
    rw [hv]
    by_cases ht : i = t
    · subst i
      exact ⟨1,by simp⟩
    exact ⟨0,by simp [ht]⟩)
  refine ⟨⟨d • v,hm⟩,(φ d : ℂ_[p.val]),?_,?_⟩
  · rw [PadicComplex.norm_extends]
    exact integral_unit_norm p φ hd
  funext i
  have he : C (d • v) = (d : L) • Pi.single t 1 := by
    change C ((d : L) • v) = _
    rw [map_smul,hv]
  change (φ (C (d • v) i) : ℂ_[p.val]) = _
  rw [he,Pi.smul_apply,smul_eq_mul]
  by_cases ht : i = t
  · subst i
    simp
  simp [ht]

end Colmez.Local.Good
