import SharedLean.CM.IdealGenerator

/-!
# Integral functionals as fractional multiplications

For a nonzero integral ideal I, evaluation on a single nonzero element
identifies its dual with multiplications in the inverse ideal. The
multiplications work on IJ for every fractional ideal J at once.
-/
noncomputable section
open Module FractionalIdeal
open scoped nonZeroDivisors
namespace SharedLean.CM
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {I : Ideal R}

theorem dual_scalar_exists (hi : I ≠ ⊥) (u : Dual R I) :
    ∃ c : K, ∀ x : I, c * algebraMap R K x = algebraMap R K (u x) := by
  obtain ⟨y,hy,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  have hne : algebraMap R K y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hn
  refine ⟨algebraMap R K (u ⟨y,hy⟩) / algebraMap R K y,fun x => ?_⟩
  rw [div_mul_eq_mul_div,div_eq_iff hne,← map_mul,← map_mul,dual_commutes u ⟨y,hy⟩ x]

def dual_scalar (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (hi : I ≠ ⊥) (u : Dual R I) : K :=
  (dual_scalar_exists (K := K) hi u).choose

theorem dual_scalar_eval (hi : I ≠ ⊥) (u : Dual R I) (x : I) :
    dual_scalar K hi u * algebraMap R K x = algebraMap R K (u x) :=
  (dual_scalar_exists hi u).choose_spec x

theorem dual_scalar_incl (hi : I ≠ ⊥) : dual_scalar K hi I.subtype = 1 := by
  obtain ⟨y,hy,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  have hne : algebraMap R K y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hn
  apply mul_right_cancel₀ hne
  rw [one_mul]
  exact dual_scalar_eval hi I.subtype ⟨y,hy⟩

theorem dual_scalar_mem (hi : I ≠ ⊥) (u : Dual R I) (J : FractionalIdeal R⁰ K) {z : K}
    (hz : z ∈ (I : FractionalIdeal R⁰ K) * J) : dual_scalar K hi u * z ∈ J := by
  have hs : spanSingleton R⁰ (dual_scalar K hi u) * (I : FractionalIdeal R⁰ K) ≤ 1 := by
    apply spanSingleton_mul_le_iff.mpr
    intro x hx
    obtain ⟨x,hxi,rfl⟩ := (mem_coeIdeal _).mp hx
    exact (mem_one_iff _).mpr ⟨u ⟨x,hxi⟩,(dual_scalar_eval hi u ⟨x,hxi⟩).symm⟩
  have ht : spanSingleton R⁰ (dual_scalar K hi u) * ((I : FractionalIdeal R⁰ K) * J) ≤ J := by
    rw [← mul_assoc]
    calc
      _ ≤ 1 * J := by gcongr
      _ = _ := one_mul _
  exact spanSingleton_mul_le_iff.mp ht _ hz

end SharedLean.CM
