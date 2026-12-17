import ColmezArithmetic.SeparationWeilExactOrder
import ColmezArithmetic.SeparationWeilPeriods
import ColmezArithmetic.SeparationWeilOrigin

/-!
# Recovering the marked period lattice from the finite pairings

The finite test is formulated on the raw exponential. In particular
it is independent of any proposed description of its period kernel.
When one input is zero, comparison with the value at the zero multiple
forces the finite character to be trivial.
-/
noncomputable section
open New New.Variety New.Space New.Arakelov New.stdLattice NumberField CategoryTheory
open AlgebraicGeometry CommRingCat Matrix
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical Matrix
namespace Colmez.Vacuum.WeilComparison
open Refinement
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {σ : L →+* ℂ} [ModuleObj (𝓞 E) B.A]
    {J : Type} (M : LineBundle B.A.left J)
    (f : TorusSpace E →+ (Over.mk (complexBase σ) ⟶ B.A)) {N : ℕ}

abbrev generatorImage (hN : N ≠ 0) := f (realImage (divisionGenerator E hN))

def FinitePairing : Prop :=
  ∀ N : ℕ, ∀ hN : N ≠ 0, ∃ u, (commLine M N).IsFrame u ∧
    ∀ a b : 𝓞 E, ∀ i j k : J,
      LandsIn (a • generatorImage f hN).left (M.opens i) →
      LandsIn (b • generatorImage f hN).left (M.opens j) →
      LandsIn (f 0).left (M.opens k) →
      u (commIndex i j k) (of ℂ)
        (lift (a • generatorImage f hN) (lift (b • generatorImage f hN) 0)).left =
        selfDualAddChar E (star ((b : E) • divisionAddress E N) ⬝ᵥ
          (N • ((a : E) • divisionAddress E N))) *
        u (commIndex k k k) (of ℂ) (0 : Over.mk (complexBase σ) ⟶ Triple B.A).left

variable {M f}
set_option maxHeartbeats 1350000 in
theorem FinitePairing.annihilator (Q : FinitePairing (B := B) M f) (hN : N ≠ 0)
    (a : 𝓞 E) (ha : a • generatorImage f hN = 0) (b : 𝓞 E) :
    selfDualAddChar E (star ((b : E) • divisionAddress E N) ⬝ᵥ
      (N • ((a : E) • divisionAddress E N))) = 1 := by
  obtain ⟨u,hu,h⟩ := Q N hN
  obtain ⟨j,hj⟩ := M.exists_landsIn (b • generatorImage f hN).left
  obtain ⟨k,hk⟩ := M.exists_landsIn (f 0).left
  have hk' := hk
  rw [map_zero] at hk'
  have h₁ := h a b k j k (by rw [ha]; exact hk') hj hk
  have h₂ := h 0 b k j k (by rw [zero_smul]; exact hk') hj hk
  rw [ha] at h₁
  rw [zero_smul] at h₂
  rw [show ((0 : 𝓞 E) : E) = 0 by rfl,zero_smul,smul_zero,dotProduct_zero,AddChar.map_zero_eq_one] at h₂
  let _ : ModuleObj ℤ B.A := New.instModuleObjInt
  have hz := rosati_zero M (N : ℤ) (N : ℤ) hk'
  exact mul_right_cancel₀ (hu.2 _ _ _ hz).ne_zero (h₁.symm.trans h₂)

theorem FinitePairing.tests (Q : FinitePairing (B := B) M f)
    (act : ∀ a : 𝓞 E, ∀ z, f (diagonal a z) = a • f z)
    (tor : ∀ (N : ℕ) (hN : N ≠ 0), N • generatorImage f hN = 0) :
    TestsGenerators f := by
  intro N hN a
  rw [diagonal_real,act]
  exact exact_order_of_pairing hN _ (tor N hN) (Q.annihilator hN) a

end Colmez.Vacuum.WeilComparison
