import ColmezArithmetic.SeparationExitAverage
import Lib.General.NumberTheory.TotallyRealBase

/-!
# Ramification and the denominator of the exit count

The inertia stabilizer of a label E → K is precisely the relative
inertia group of K over its image. The tower formula therefore gives
the absolute ramification index of the place of E as the cardinality
of every residue fibre.
-/

noncomputable section
open New NumberField Finset MulAction
open scoped Classical Pointwise
namespace Colmez
local instance (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [IsGalois ℚ K] {p : Nat.Primes}
local notation "G" => (K ≃ₐ[ℚ] K)
local notation "X" => (E →ₐ[ℚ] K)

/-- A Frobenius lift based at the specified p-adic embedding. -/
def padicPrimeLift (p : Nat.Primes) (ι : K →+* PadicAlgCl p.val) : PrimeLift K p.val := by
  let w := placeOfEmb ι
  have := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let h := IsArithFrobAt.exists_of_isInvariant ℤ G w.asIdeal
  exact ⟨w.asIdeal, w.isPrime, padic_place_liesOver ι, h.choose, h.choose_spec⟩

private def inertiaStabilizerEquiv [Algebra E K] [IsScalarTower ℚ E K] (P : Ideal (𝓞 K)) :
    stabilizer (P.inertia G) (IsScalarTower.toAlgHom ℚ E K) ≃ P.inertia (K ≃ₐ[E] K) where
  toFun i := ⟨{ i.val.val with
    commutes' := fun x => AlgHom.congr_fun (mem_stabilizer_iff.mp i.property) x }, i.val.property⟩
  invFun i := ⟨⟨i.val.restrictScalars ℚ, i.property⟩, mem_stabilizer_iff.mpr
    (AlgHom.ext fun x => i.val.commutes x)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem inertia_card_at (p : Nat.Primes) (ι : K →+* PadicAlgCl p.val) :
    Fintype.card ((placeOfEmb ι).asIdeal.inertia G) = (placeOfEmb ι).asIdeal.ramificationIdx ℤ := by
  have := padic_place_liesOver ι
  have hp := Nat.prime_iff_prime_int.mp p.property
  have := Ideal.isPrime_span_singleton_of_prime hp
  have := Ring.HasFiniteQuotients.finiteQuotient (mt Ideal.span_singleton_eq_bot.mp hp.ne_zero)
  rw [← Nat.card_eq_fintype_card, Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(p.val : ℤ)}),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ (placeOfEmb ι).asIdeal G]

/-- The denominator counts the lifts of a single residue embedding. -/
theorem residueFiber_card (τ : X) (p : Nat.Primes) (ι : K →+* PadicAlgCl p.val) (h : ℕ) :
    (residueFiber τ p ι h).card = (placeOfEmb (ι.comp τ.toRingHom)).asIdeal.ramificationIdx ℤ := by
  let _ := τ.toAlgebra
  have : IsScalarTower ℚ E K := IsScalarTower.of_algebraMap_eq' τ.comp_algebraMap.symm
  have := IsGalois.tower_top_of_isGalois ℚ E K
  have := IsGaloisGroup.of_isGalois E K
  have := IsGaloisGroup.of_isFractionRing (K ≃ₐ[E] K) (𝓞 E) (𝓞 K) E K
  let P := (placeOfEmb ι).asIdeal
  let w := placeOfEmb (ι.comp τ.toRingHom)
  have : P.LiesOver w.asIdeal := by
    refine ⟨Ideal.ext fun x => ?_⟩
    rw [Ideal.mem_under, show P = (placeOfEmb ι).asIdeal from rfl, mem_placeOfEmb]
    rw [mem_placeOfEmb]; rfl
  have := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have hs : Fintype.card (stabilizer (P.inertia G) τ) = P.ramificationIdx (𝓞 E) := by
    rw [← Nat.card_eq_fintype_card]
    have he : Nat.card (stabilizer (P.inertia G) τ) = Nat.card (P.inertia (K ≃ₐ[E] K)) :=
      Nat.card_congr (inertiaStabilizerEquiv (E := E) P)
    rw [he, Ideal.card_inertia_eq_ramificationIdxIn w.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx _ P (K ≃ₐ[E] K)]
  have ho := orbit_count _ _ _ ((padicPrimeLift p ι).orbit_iff τ ι 1 (one_smul _ _) h)
  rw [inv_one, one_smul] at ho
  change (residueFiber τ p ι h).card * Fintype.card (stabilizer (P.inertia G) τ) =
    Fintype.card (P.inertia G) at ho
  rw [hs, inertia_card_at p ι, Ideal.ramificationIdx_tower (R := ℤ) w.asIdeal P] at ho
  exact Nat.eq_of_mul_eq_mul_right (P.ramificationIdx_pos (𝓞 E)) ho

/-- d is the number of chosen-type labels over the residue embedding. -/
def residueMarked (S : Set X) (τ : X) (p : Nat.Primes) (ι : K →+* PadicAlgCl p.val)
    (h : ℕ) : ℕ := ((residueFiber τ p ι h).filter (· ∈ S)).card

/-- The identity 1 − d/e holds with no restriction on ramification. -/
theorem residueExit_eq_one_sub (S : Set X) (τ : X) (p : Nat.Primes)
    (ι : K →+* PadicAlgCl p.val) (h : ℕ) :
    residueExit S τ p ι h = 1 - (residueMarked S τ p ι h : ℝ) /
      (placeOfEmb (ι.comp τ.toRingHom)).asIdeal.ramificationIdx ℤ := by
  let t := residueFiber τ p ι h
  have hp : 0 < t.card := (residueFiber_card τ p ι h).symm ▸ Ideal.ramificationIdx_pos ℤ _
  rw [← residueFiber_card τ p ι h, eq_sub_iff_add_eq, residueExit, residueMarked, ← add_div,
    ← Nat.cast_add, add_comm, card_filter_add_card_filter_not]
  exact div_self (by exact_mod_cast hp.ne')

end Colmez
