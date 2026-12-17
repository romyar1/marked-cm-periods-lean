import ColmezArithmetic.NewmanEuler
import ColmezArithmetic.NewmanReduction
import TauCeti.RepresentationTheory.CharacterTable.Completeness

/-!
# Reduction to odd irreducible Artin functions

The involution acts by a sign in an irreducible representation. Projecting
the character spanning theorem of Tau Ceti onto the minus eigenspace allows
all analytic and functional-equation inputs to be made for odd irreducible
characters alone.
-/

noncomputable section
open SharedLean.CM Filter Topology
open scoped Classical
namespace Colmez
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (c : Conjugation G)

/-- Schur's lemma for the central involution, over the complex numbers. -/
theorem irreducible_parity (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    ρ c.val = 1 ∨ ρ c.val = -1 := by
  let A : ρ.IntertwiningMap ρ := ⟨ρ c.val - 1, fun g => by
    change (ρ c.val - 1) * ρ g = ρ g * (ρ c.val - 1)
    rw [sub_mul, mul_sub, one_mul, mul_one, ← map_mul, ← map_mul, c.central]⟩
  rcases Representation.IsIrreducible.injective_or_eq_zero A with hi | he
  · right
    ext v
    change ρ c.val v = -v
    apply hi
    change ρ c.val (ρ c.val v) - ρ c.val v = ρ c.val (-v) - -v
    have h : ρ c.val (ρ c.val v) = v := by
      change (ρ c.val * ρ c.val) v = v
      rw [← map_mul, c.sq, map_one]
      rfl
    rw [h, map_neg]
    abel
  · left
    exact sub_eq_zero.mp (congrArg Representation.IntertwiningMap.toLinearMap he)

/-- Projection onto the minus eigenspace in the space of functions. -/
def projectOdd : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun u g := (u g - u (c.val * g)) / 2
  map_add' u v := by
    funext g
    simp only [Pi.add_apply]
    ring
  map_smul' a u := by
    funext g
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

variable [Fintype G]

/-- Linear induction principle for odd class functions. -/
theorem odd_class_induction {P : (G → ℂ) → Prop}
    (hzero : P 0) (hadd : ∀ u v, P u → P v → P (u + v))
    (hsmul : ∀ (a : ℂ) u, P u → P (a • u))
    (hchar : ∀ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)),
      ρ.IsIrreducible → ρ c.val = -1 → P ρ.character)
    {u : G → ℂ} (hu : IsClass u) (ho : ∀ g, u (c.val * g) = -u g) : P u := by
  let : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast (Nat.card_pos (α := G)).ne')
  have hu' := TauCeti.ClassFunction.le_span_irreducibleCharacters ℂ G
    (TauCeti.ClassFunction.mem_iff.mpr (show ∀ g s, u (s * g * s⁻¹) = u g from
      fun g s => hu s g))
  have he : projectOdd c u = u := by
    funext g
    change (u g - u (c.val * g)) / 2 = u g
    rw [ho]
    ring
  rw [← he]
  refine Submodule.span_induction (p := fun v _ => P (projectOdd c v)) ?_ ?_ ?_ ?_ hu'
  · rintro _ ⟨n, ρ, hirr, rfl⟩
    rcases irreducible_parity c ρ with he | he
    · have hz : projectOdd c ρ.character = 0 := by
        funext g
        simp [projectOdd, Representation.character, map_mul, he]
      exact hz.symm ▸ hzero
    · have he' : projectOdd c ρ.character = ρ.character := by
        funext g
        have hneg : ρ (c.val * g) = -ρ g := by
          rw [map_mul, he]
          apply LinearMap.ext
          intro v
          change -((1 : Module.End ℂ (Fin n → ℂ)) (ρ g v)) = -(ρ g v)
          rfl
        change (LinearMap.trace ℂ _ (ρ g) - LinearMap.trace ℂ _ (ρ (c.val * g))) / 2 =
          LinearMap.trace ℂ _ (ρ g)
        rw [hneg, map_neg]
        ring
      rw [he']
      exact hchar n ρ hirr he
  · rwa [map_zero]
  · intro v w _ _ hv hw
    rw [map_add]
    exact hadd _ _ hv hw
  · intro a v _ hv
    rw [map_smul]
    exact hsmul _ _ hv

/-- It suffices to supply the odd functional equation on irreducibles. -/
theorem oddFunctionalEquation_of_irreducible (Z₀ Z₁ μ : Functional G)
    (h : ∀ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)),
      ρ.IsIrreducible → ρ c.val = -1 →
      Z₀ (dual ρ.character) + μ ρ.character =
        -Z₁ ρ.character + ρ.character 1 *
          ((Real.eulerMascheroniConstant : ℂ) + Real.log (2 * Real.pi))) :
    OddFunctionalEquation c Z₀ Z₁ μ := by
  intro b hb ho
  refine odd_class_induction c (P := fun u => Z₀ (dual u) + μ u =
    -Z₁ u + u 1 * ((Real.eulerMascheroniConstant : ℂ) + Real.log (2 * Real.pi)))
    ?_ ?_ ?_ h hb ho
  · simp
  · intro u v hu hv
    simp only [map_add, Pi.add_apply]
    linear_combination hu + hv
  · intro a u hu
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    linear_combination a * hu

end Colmez
