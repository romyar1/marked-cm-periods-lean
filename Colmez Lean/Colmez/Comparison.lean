import Colmez.Height
import SharedLean.CM.Discriminant
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Comparison and induction of the mark (§2.1–2)

Here `P`, `Z₀`, `Z₁`, and `μ` are linear maps on the space of functions,
of which only the indicated class-function restrictions are used. We
express the odd Artin functional equation and the geometric comparison as
hypotheses. The trivial-character evaluation is a theorem about ζ itself.
-/

noncomputable section
open NumberField SharedLean.CM
open scoped Real Classical ComplexOrder
namespace Colmez

theorem trivial_log_derivative :
    deriv riemannZeta 0 / riemannZeta 0 = (Real.log (2 * π) : ℂ) := by
  rw [deriv_riemannZeta_zero, riemannZeta_zero, Complex.ofReal_log (by positivity)]
  push_cast
  ring

variable {G : Type*} [Group G]

/-- The odd combination denoted by ψ in §11. -/
def oddPart (a : G → ℂ) : G → ℂ := (2 : ℂ) • a - 1

def OddFunctionalEquation (c : Conjugation G) (Z₀ Z₁ μ : Functional G) : Prop :=
  ∀ b : G → ℂ, IsClass b → (∀ g, b (c.val * g) = -b g) →
    Z₀ (dual b) + μ b =
      -Z₁ b + b 1 * ((Real.eulerMascheroniConstant : ℂ) + Real.log (2 * π))

/-- Equation (2.2), in the normalization in which the period functional
has the opposite sign from Zhao's displayed functional. -/
def ComponentIdentity (P μ : Functional G) (a : G → ℂ) (H rd : ℝ) : Prop :=
  2 * (H : ℂ) = -2 * P a + Real.log (2 * π) + Real.log rd - 2 * μ a

def threshold (Z₁ : Functional G) (a : G → ℂ) (rd : ℝ) : ℂ :=
  (Real.log (rd / (2 * π)) : ℂ) - Real.eulerMascheroniConstant + Z₁ (oddPart a)

theorem comparison (c : Conjugation G) (P Z₀ Z₁ μ : Functional G)
    (hz : Z₀ 1 = deriv riemannZeta 0 / riemannZeta 0) (hm : μ 1 = 0)
    (hfe : OddFunctionalEquation c Z₀ Z₁ μ)
    (a : G → ℂ) (ha : IsClass a) (ha1 : a 1 = 1)
    (hp : ∀ g, a g + a (c.val * g) = 1)
    {H rd : ℝ} (hr : 0 < rd) (hcomp : ComponentIdentity P μ a H rd) :
    2 * (H : ℂ) = threshold Z₁ a rd + 2 * discrepancy P Z₀ a := by
  have hodd (g : G) : oddPart a (c.val * g) = -oddPart a g := by
    simp only [oddPart, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    linear_combination 2 * hp g
  have hc : IsClass (oddPart a) := by
    intro s g
    simp only [oddPart, Pi.sub_apply, Pi.smul_apply, ha s g, Pi.one_apply]
  have hf := hfe _ hc hodd
  have e : oddPart a 1 = 1 := by simp [oddPart, ha1]; norm_num
  have do1 : dual (1 : G → ℂ) = 1 := rfl
  have hd : dual (oddPart a) = (2 : ℂ) • dual a - 1 := by
    rw [oddPart, map_sub, map_smul, do1]
  have hm' : μ (oddPart a) = 2 * μ a := by simp [oddPart, hm]
  rw [e, hd, map_sub, map_smul, smul_eq_mul, hz, trivial_log_derivative, hm'] at hf
  rw [threshold, Real.log_div hr.ne' (by positivity), Complex.ofReal_sub,
    discrepancy, LinearMap.sub_apply, LinearMap.comp_apply]
  unfold ComponentIdentity at hcomp
  linear_combination hcomp - hf

variable [Fintype G]

theorem marked_one {X : Type*} [MulAction G X] (S : Set X) {τ : X} (ht : τ ∈ S) :
    marked S τ (1 : G) = 1 := by
  simp [marked, av_apply, markedRaw, ind, ht, Fintype.card_ne_zero]

/-- Both equalities in Corollary 2.3 for an equivariant restriction of
embeddings, assuming the two component identities in a common closure. -/
theorem induced_height
    (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {X Y : Type*} [MulAction G X] [MulAction G Y]
    (p : Y → X) (hp : ∀ (g : G) y, p (g • y) = g • p y)
    (S : Set X) (τ : Y) (P μ : Functional G) {H H' : ℝ}
    (h : ComponentIdentity P μ (marked S (p τ)) H (rootDiscr K))
    (h' : ComponentIdentity P μ (marked (p ⁻¹' S) τ) H' (rootDiscr L)) :
    2 * H' - 2 * H = Real.log (rootDiscr L / rootDiscr K) ∧
    Real.log (rootDiscr L / rootDiscr K) =
      Real.log ((differentIdeal (𝓞 K) (𝓞 L)).absNorm : ℝ) / Module.finrank ℚ L := by
  refine ⟨?_, log_rootDiscr_ratio K L⟩
  rw [marked_preimage p hp] at h'
  rw [Real.log_div (SharedLean.CM.rootDiscr_pos L).ne' (SharedLean.CM.rootDiscr_pos K).ne']
  apply Complex.ofReal_injective
  push_cast
  unfold ComponentIdentity at h h'
  linear_combination h' - h

end Colmez
