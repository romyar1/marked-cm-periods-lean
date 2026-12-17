import ColmezArithmetic.TateHalfLabel

/-!
# Rescaling the marked generators

A change of period coordinates by q multiplies the finite Weil frame
by q and by the conjugating integral unit. In the original target
coordinates every new generator therefore has the transported label.
-/
noncomputable section
open New New.Variety NumberField
open scoped Classical
namespace Colmez.Vacuum
variable {E : Type} [Field E] [CMType E] {N : ℕ}

def divisionLift (V : WeilData E) (hN : N ≠ 0) : Unit → E :=
  letI := V
  halfLift N (divisionGenerator E hN)

def labelIn (V : WeilData E) (u : Unit → E) : Unit → 𝔸f E :=
  letI := V
  finiteImage u

theorem labelIn_divisionLift (V : WeilData E) (hN : N ≠ 0) :
    torsionClass (labelIn V (divisionLift V hN)) = torsionClass (halfLabel E N) := by
  let := V
  exact generator_label hN

theorem rescaled_label (V W : WeilData E) {q : E} (hq : q ≠ 0) (a : (Ô E)ˣ)
    (he : V.α.val = algebraMap E (𝔸f E) q * W.α.val * a.val.val) (u : Unit → E) :
    labelIn W (q⁻¹ • u) = a.val.val • labelIn V u := by
  funext i
  change W.α.inv * algebraMap E (𝔸f E) (q⁻¹ * u i) =
    a.val.val * (V.α.inv * algebraMap E (𝔸f E) (u i))
  apply V.α.mul_right_inj.mp
  rw [← mul_assoc V.α.val,he,map_mul]
  have eq : algebraMap E (𝔸f E) q * algebraMap E (𝔸f E) q⁻¹ = 1 := by
    rw [← map_mul,mul_inv_cancel₀ hq,map_one]
  calc
    _ = (algebraMap E (𝔸f E) q * algebraMap E (𝔸f E) q⁻¹) * (W.α.val * W.α.inv) *
        a.val.val * algebraMap E (𝔸f E) (u i) := by ring
    _ = a.val.val * algebraMap E (𝔸f E) (u i) := by rw [eq,W.α.val_inv,one_mul,one_mul]
    _ = _ := by rw [← he]; rw [mul_left_comm V.α.val,← mul_assoc V.α.val,V.α.val_inv,one_mul]

theorem rescaled_division (V W : WeilData E) {q : E} (hq : q ≠ 0) (a : (Ô E)ˣ)
    (he : V.α.val = algebraMap E (𝔸f E) q * W.α.val * a.val.val) (hN : N ≠ 0) :
    torsionClass (labelIn W (q⁻¹ • divisionLift V hN)) =
      torsionClass (a.val.val • halfLabel E N) := by
  rw [rescaled_label V W hq a he]
  apply torsionClass_eq_iff.mpr
  intro i
  change a.val.val * labelIn V (divisionLift V hN) i - a.val.val * halfLabel E N i ∈ Ô E
  rw [← mul_sub]
  exact mul_mem a.val.property (torsionClass_eq_iff.mp (labelIn_divisionLift V hN) i)

end Colmez.Vacuum
