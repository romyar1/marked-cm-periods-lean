import ColmezArithmetic.LinePrime
import ColmezArithmetic.LineFields

/-!
# Characters of the inducing lines

We express the character of each one-dimensional representation as
a multiplicative character of the relative Galois group. The trace
formula for the dual uses the inverse character, including at the
ramified primes.
-/
noncomputable section
open SharedLean.Artin SharedLean.CM NumberField Finset IntermediateField
open scoped Classical
namespace Colmez
variable {G : Type*} [Group G]

def lineCharacter (ρ : Representation ℂ G (Fin 1 → ℂ)) : G →* ℂ where
  toFun := ρ.character
  map_one' := by simp [Representation.char_one]
  map_mul' x y := by
    have h : Module.finrank ℂ (Fin 1 → ℂ) = 1 := by simp
    obtain ⟨a,ha,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h (ρ x)
    change LinearMap.trace ℂ _ (ρ (x * y)) = LinearMap.trace ℂ _ (ρ x) * _
    rw [map_mul, ha, smul_mul_assoc, show LinearMap.id * ρ y = ρ y from one_mul _, map_smul, map_smul,
      LinearMap.trace_id, h]
    simp [Representation.character]

theorem lineCharacter_odd (ρ : Representation ℂ G (Fin 1 → ℂ)) {c : G} (h : ρ c = -1) :
    lineCharacter ρ c = -1 := by
  change LinearMap.trace ℂ _ (ρ c) = _
  rw [h, map_neg]
  simp

def inverseLine (χ : G →* ℂ) : G →* ℂ where
  toFun g := χ g⁻¹
  map_one' := by simp
  map_mul' x y := by rw [mul_inv_rev, map_mul, mul_comm]

theorem ind_dual [Fintype G] (H : Subgroup G) (χ : H →* ℂ) :
    dual (H.indClassFun χ) = H.indClassFun (inverseLine χ) := by
  let := Fintype.ofFinite (G ⧸ H)
  funext g
  change H.indClassFun χ g⁻¹ = _
  rw [Subgroup.indClassFun_apply, Subgroup.indClassFun_apply]
  refine sum_congr rfl fun x _ => ?_
  have he (x : G) : x⁻¹ * g⁻¹ * x = (x⁻¹ * g * x)⁻¹ := by simp [mul_assoc]
  rw [he]
  split
  next h =>
    rw [dite_eq_left (H.inv_mem_iff.mp h)]
    rfl
  next h => rw [dite_eq_right (mt H.inv_mem h)]

variable {K : Type} [Field K] [NumberField K] (H : Subgroup (K ≃ₐ[ℚ] K))

def relativeLine (χ : H →* ℂ) : (K ≃ₐ[fixedField H] K) →* ℂ :=
  χ.comp (subgroupEquivAlgEquiv H).symm.toMonoidHom

theorem residueTrace_relative (χ : H →* ℂ) (W : Ideal (𝓞 K)) (q : ℕ) :
    residueTrace W q H χ = powerSum W q (relativeLine H χ) := by
  refine Fintype.sum_equiv (subgroupEquivAlgEquiv H).toEquiv _ _ fun y => ?_
  have hval : relativeLine H χ (subgroupEquivAlgEquiv H y) = χ y := by simp [relativeLine]
  have he : LiftsPower W q (subgroupEquivAlgEquiv H y) ↔ LiftsPower W q y.val := by
    have hh (x : 𝓞 K) : (subgroupEquivAlgEquiv H y) • x = y.val • x := rfl
    simp only [LiftsPower, hh]
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, he, hval]

end Colmez
